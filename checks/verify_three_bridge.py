"""Cleanly check the full Grassmannian incidence and action under the pinned Lake environment.

Run from the project root: lake env python -B checks/verify_three_bridge.py
Outputs in three-bridge-evidence. No existing object files or network needed for this
project. Dependencies must already have been built (or cached).
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "ThreePlane"
OUT = ROOT / "three-bridge-evidence"
CHECK = ("ThreeBridgeGuide", "ThreeBridgeDependencies", "ReplayThreeBridge")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", re.M)


def key(path):
    return path.relative_to(ROOT).as_posix()


def sources(*roots):
    files = {}
    def collect(name):
        if name in files:
            return
        f = ROOT / (name.replace(".", "/") + ".lean")
        files[name] = f
        for dep in IMPORT.findall(f.read_text(encoding="utf-8")):
            if dep.startswith(("ThreePlane", "ThreeCover", "ThreeFlags", "ThreeTest", "ThreeBridge", "Schubert.")):
                collect(dep)
    for name in roots or ("ThreeBridge",):
        collect(name)
    return files


def fingerprints(src):
    checks = [ROOT / "checks" / (c + ".lean") for c in CHECK]
    files = [*src.values(), *checks, Path(__file__).resolve()]
    files += [ROOT / f for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    return {key(f): hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(files)}


def order(src, roots):
    stack, seen, ordered = [], set(), []

    def visit(name):
        if name in stack:
            raise ValueError("Cycle at " + name)
        if name in seen:
            return
        stack.append(name)
        for dep in IMPORT.findall(src[name].read_text(encoding="utf-8")):
            if dep.startswith(("ThreePlane", "ThreeCover", "ThreeFlags", "ThreeTest", "ThreeBridge", "Schubert.")):
                visit(dep)
            elif dep.split(".")[0] not in {"Lean", "Std", "Init", "Mathlib", "Batteries"}:
                raise ValueError("Unexpected direct dependency " + dep)
        stack.pop()
        seen.add(name)
        ordered.append(name)

    for root in roots:
        visit(root)
    extra = set(src).difference(seen)
    if extra:
        raise ValueError(f"Unreachable modules {sorted(extra)}")
    return ordered


def main():
    os.chdir(ROOT)
    sys.stdout.reconfigure(encoding="utf-8")
    gated = len(sys.argv) == 3 and sys.argv[1] == "--gate"
    if len(sys.argv) > 1 and not gated:
        raise SystemExit("Expected no options or --gate FILE")
    first = ("ThreeTest", "Schubert.AtlasGrassmannian", "Schubert.ClosedRule") if gated else ()
    src = sources(*first)
    before = fingerprints(src) if not first else {key(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in src.values()}
    names = order(src, first or ("ThreeBridge",))
    OUT.mkdir(exist_ok=True)
    log = (OUT / "verification.txt").open("w", encoding="utf-8", newline="\n")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    lean = shutil.which("lean")
    if not lean or "LEAN_PATH" not in env:
        raise SystemExit("Use lake env python -B checks/verify_three_bridge.py")

    def record(s):
        print(s, flush=True)
        print(s, file=log, flush=True)

    def run(*args, capture=None):
        result = subprocess.run([lean, *args], env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8")
        txt = result.stdout.strip()
        if result.returncode:
            record(txt)
            raise SystemExit(f"Lean failed ({result.returncode}) on {args[-1]}")
        if capture:
            (OUT / capture).write_text(txt + "\n", encoding="utf-8", newline="\n")
            record("See " + capture)
        elif txt:
            record(txt)
        return txt

    work = ROOT / ".lake"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="fresh-bridge-", dir=work) as temp:
        other = [p for p in env["LEAN_PATH"].split(os.pathsep)
                 if p and (not Path(p).resolve().is_relative_to(ROOT)
                           or Path(p).resolve().is_relative_to(work / "packages"))]
        env["LEAN_PATH"] = os.pathsep.join([temp, *other])
        version = run("--version")
        expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        if "version " + expected + "," not in version:
            raise SystemExit("Unexpected Lean version")
        record(f"Compiling {len(names)} modules into an empty temporary directory")
        def build(name):
            dest = Path(temp) / (name.replace(".", "/") + ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            record("check " + name)
            run("-j1", "-DwarningAsError=true", "-o", str(dest), key(src[name]))
        for name in names:
            build(name)
        if gated:
            record("Prefix compiled. Waiting for new sources.")
            limit = time.monotonic() + 3300
            while not Path(sys.argv[2]).is_file():
                if time.monotonic() > limit:
                    raise SystemExit("Run terminated before downstream sources")
                time.sleep(2)
            src = sources()
            full = fingerprints(src)
            if not before.items() <= full.items():
                raise SystemExit("Upstream source changed while checking the graph")
            done = set(names)
            names = order(src, ("ThreeBridge",))
            before = full
            record(f"Checking remaining {len(names)-len(done)} modules with unchanged upstream inputs")
            for name in names:
                if name not in done:
                    build(name)
        run("-j1", "-DwarningAsError=true", "checks/ThreeBridgeGuide.lean", capture="statements.txt")
        run("-j1", "-DwarningAsError=true", "checks/ThreeBridgeDependencies.lean")
        replay = run("-j1", "--run", "checks/ReplayThreeBridge.lean")
        if f"Passed {len(names)} modules with " not in replay:
            raise SystemExit("Incomplete replay")
        if fingerprints(sources()) != before:
            raise SystemExit("Sources changed during verification")
    (OUT / "sources.json").write_text(json.dumps(before, indent=2) + "\n",
                                     encoding="utf-8", newline="\n")
    record(f"Verified {len(names)} modules and {len(before)} fingerprints.")
    log.close()


if __name__ == "__main__":
    main()
