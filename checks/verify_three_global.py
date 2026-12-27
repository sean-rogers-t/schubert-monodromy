"""Cleanly check the full Grassmannian incidence and action under the pinned Lake environment.

Run from the project root: lake env python -B checks/verify_three_global.py
Outputs in three-global-evidence. No existing object files or network needed for this
project. Dependencies must already have been built (or cached).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import lru_cache
from threading import Lock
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
OUT = ROOT / "three-global-evidence"
CHECK = ("ThreeGlobalGuide", "ThreeGlobalRaw", "BlocksRaw", "ThreeGlobalDependencies", "ReplayThreeGlobal")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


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
            if dep.startswith(("ThreePlane", "ThreeCover", "ThreeFlags", "ThreeTest", "ThreeBridge", "ThreeGlobal", "Schubert.")):
                collect(dep)
    for name in roots or ("ThreeGlobal",):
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
            if dep.startswith(("ThreePlane", "ThreeCover", "ThreeFlags", "ThreeTest", "ThreeBridge", "ThreeGlobal", "Schubert.")):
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


def parallel_build(src, names, done, build, jobs):
    """Build only ready modules. 'order' has already checked the entire DAG."""
    deps = {k: {d for d in IMPORT.findall(f.read_text(encoding="utf-8")) if d in src}
            for k, f in src.items()}
    children = {k: [] for k in names}
    for k in names:
        for d in deps[k]:
            children[d].append(k)

    @lru_cache(None)
    def depth(k):
        return 1 + max((depth(t) for t in children[k]), default=0)

    finished = set(done)
    pending = set(names) - finished
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted((k for k in pending if deps[k] <= finished),
                           key=lambda k: (-depth(k), k))
            for k in ready[:jobs - len(running)]:
                pending.remove(k)
                running[pool.submit(build, k)] = k
            if not running:
                raise RuntimeError("No module ready for compilation")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in completed:
                f.result()
                finished.add(running.pop(f))
    if finished != set(names):
        raise RuntimeError("Incomplete build")


def main():
    os.chdir(ROOT)
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiled-bridge", type=Path)
    parser.add_argument("--jobs", type=int, default=1, help="parallel single-threaded Lean processes")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("--jobs must be positive")
    src = sources()
    before = fingerprints(src)
    names = order(src, ("ThreeGlobal",))
    OUT.mkdir(exist_ok=True)
    log = (OUT / "verification.txt").open("w", encoding="utf-8", newline="\n")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    lean = shutil.which("lean")
    if not lean or "LEAN_PATH" not in env:
        raise SystemExit("Use lake env python -B checks/verify_three_global.py")

    lock = Lock()

    def record(s):
        with lock:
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
    with tempfile.TemporaryDirectory(prefix="fresh-global-", dir=work) as temp:
        other = [p for p in env["LEAN_PATH"].split(os.pathsep)
                 if p and (not Path(p).resolve().is_relative_to(ROOT)
                           or Path(p).resolve().is_relative_to(work / "packages"))]
        env["LEAN_PATH"] = os.pathsep.join([temp, *other])
        version = run("--version")
        expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        if "version " + expected + "," not in version:
            raise SystemExit("Unexpected Lean version")
        done = set()
        if opts.compiled_bridge is not None:
            compiled = opts.compiled_bridge
            old = json.loads((ROOT / "three-bridge-evidence" / "sources.json").read_text())
            for filename,digest in old.items():
                if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
                    raise SystemExit("Changed bridge input " + filename)
            done = set(sources("ThreeBridge"))
            if not done.issubset(names):
                raise SystemExit("Incomplete prefix")
            for n in sorted(done):
                for ext in [".olean",".olean.private",".olean.server",".ir"]:
                    rel = Path(n.replace(".", "/") + ext)
                    dest = Path(temp) / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    if (compiled/rel).exists() or ext.startswith(".olean"):
                        shutil.copyfile(compiled/rel,dest)
            record(f"Using {len(done)} modules from the clean bridge build after source hash checks")
        record(f"Compiling {len(names)-len(done)} modules. Replaying all {len(names)} modules.")
        def build(name):
            dest = Path(temp) / (name.replace(".", "/") + ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            record("check " + name)
            run("-j1", "-DwarningAsError=true", "-o", str(dest), key(src[name]))
        if opts.jobs == 1:
            for name in names:
                if name not in done:
                    build(name)
        else:
            record(f"Up to {opts.jobs} parallel Lean processes")
            parallel_build(src, names, done, build, opts.jobs)
        run("-j1", "-DwarningAsError=true", "checks/ThreeGlobalGuide.lean", capture="statements.txt")
        run("-j1", "-DwarningAsError=true", "checks/ThreeGlobalRaw.lean", capture="explicit.txt")
        run("-j1", "-DwarningAsError=true", "checks/BlocksRaw.lean", capture="blocks.txt")
        run("-j1", "-DwarningAsError=true", "checks/ThreeGlobalDependencies.lean")
        replay = run("-j1", "--run", "checks/ReplayThreeGlobal.lean")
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
