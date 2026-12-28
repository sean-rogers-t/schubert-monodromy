"""Clean Lean build and replay for the partition algorithm.
Run from the repository root under the pinned Lake environment.
Outputs and optional intermediate caches live in .lake only.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

import verify_three_global as project

ROOT = project.ROOT
LIB = ROOT / ".lake" / "partition-check"
BASE = "ThreeGlobal"
TARGET = "ThreeGlobal.ExchangeResolventAction"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def objects(name):
    return {str(f.relative_to(LIB)): sha(f) for suffix in
            [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"]
            if (f := LIB / (name.replace(".", "/") + suffix)).exists()}


def checked_objects(name):
    parts = objects(name)
    # Project sources use the Lean module system. Check the actual public,
    # server and private files, not just the number of outputs present.
    stem = str(Path(name.replace(".", "/") + ".olean"))
    if not all(stem + ext in parts for ext in ("", ".server", ".private")):
        raise ValueError("Missing module data for " + name)
    return parts


def main():
    os.chdir(ROOT)
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--compile-only", action="store_true",
                    help="build both project roots without running tests or replays")
    ap.add_argument("--resume", action="store_true",
                    help="reuse only digest-checked builds from this directory")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("positive job count required")
    if not os.environ.get("LEAN_PATH"):
        ap.error("Use lake env python -B checks/verify_partitions.py")
    if LIB.exists() and not args.resume:
        ap.error("Use --resume to continue in the existing partition-check directory")
    if not args.baseline and not args.compile_only:
        (LIB / "passed.json").unlink(missing_ok=True)
    tests = ["ClassificationStatement", "PartitionStatement", "ThreeGlobalRaw", "PartitionConsumer",
             "PartitionRun", "PartitionControls", "PartitionAlternate", "PartitionCompact",
             "PartitionExamples", "PartitionLabels", "PartitionPacketSize",
             "PartitionJacobian", "PartitionOpposite", "PartitionWitness",
             "PartitionRootTests", "PartitionDerivative", "PartitionDegreeGCD",
             "PartitionDegreeRanks", "PartitionDegreeJac", "PartitionSimplify",
             "PartitionPieri", "PartitionBounded", "PartitionFour",
             "PartitionInterval", "PartitionExecutable", "PartitionAdjacent",
             "PartitionDoubling", "PartitionLocal", "PartitionSharp", "PartitionTruncate",
             "PartitionTables", "PartitionGap", "PartitionWindow",
             "PartitionLimit", "PartitionMeets", "PartitionScalar", "PartitionRootSets",
             "PartitionCompactPoints", "PartitionPolynomial", "PartitionResolvent"]
    if len(tests) != len(set(tests)):
        raise ValueError("Duplicate test name")
    available = {p.stem for p in (ROOT / "checks").glob("Partition*.lean")}
    if available != {t for t in tests if t.startswith("Partition")}:
        raise ValueError(f"Mismatch in partition test coverage {sorted(available ^ set(tests))}")
    extra = [ROOT / "checks" / (s + ".lean") for s in tests]
    extra.extend([ROOT / "checks" / "ClassificationBodies.lean",
                  ROOT / "checks" / "verify_partitions.py"])
    inputs = {project.key(p): sha(p) for p in extra}
    for i, t in enumerate(tests):
        body = extra[i].read_text(encoding="utf-8")
        refs = {n.removeprefix("checks.") for n in project.IMPORT.findall(body)
                if n.startswith("checks.")}
        if not refs <= set(tests[:i]):
            raise ValueError(f"Out-of-order test imports {t} {refs - set(tests[:i])}")

    roots = [BASE] if args.baseline else [BASE, TARGET]
    src = project.sources(*roots)
    order = project.order(src, roots)
    hashes = project.fingerprints(src)
    pkg = ROOT / ".lake" / "packages"
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    external = [p for p in env["LEAN_PATH"].split(os.pathsep)
                if p and (not Path(p).resolve().is_relative_to(ROOT)
                          or Path(p).resolve().is_relative_to(pkg))]
    env["LEAN_PATH"] = os.pathsep.join([str(LIB), *external])
    tool = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    print(tool, flush=True)
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + version + "," not in tool:
        raise ValueError(f"Expected Lean {version}")
    LIB.mkdir(exist_ok=args.resume, parents=True)
    receipts = LIB / "receipts"
    receipts.mkdir(exist_ok=True)
    meta = {"lean": tool, "manifest": hashes["lake-manifest.json"],
            "toolchain": hashes["lean-toolchain"], "config": hashes["lakefile.toml"]}
    done = set()
    if args.resume:
        for name in order:
            receipt = receipts / (name + ".json")
            if not receipt.exists():
                continue
            try:
                old = json.loads(receipt.read_bytes())
                current = checked_objects(name)
            except ValueError:
                continue
            deps = set(project.IMPORT.findall(src[name].read_text(encoding="utf-8"))) & src.keys()
            if (old.get("meta") == meta and old["source"] == hashes[project.key(src[name])]
                    and deps <= done and old["out"] == current):
                done.add(name)
        # Invalidate every old dependent *before* compiling anything.
        # Otherwise a stop just after a changed dependency is rebuilt
        # could make an obsolete consumer look current on the next run.
        for receipt in receipts.glob("*.json"):
            if receipt.stem not in done:
                receipt.write_text("{}", encoding="utf-8")
    print(f"Reusing {len(done)}, compiling {len(src)-len(done)}", flush=True)
    start = time.time()
    def run(*args):
        p = subprocess.run(["lean", "-j1", "-DwarningAsError=true", *args], env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if p.returncode:
            print(p.stdout, flush=True)
            p.check_returncode()
        return p.stdout

    def build(name):
        out = LIB / (name.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run("-o",str(out),project.key(src[name]))
        if hashes[project.key(src[name])] != sha(src[name]):
            raise ValueError("File changed during build " + name)
        (receipts / (name+".json")).write_text(json.dumps({
            "meta":meta, "out":checked_objects(name), "source":hashes[project.key(src[name])]
        }), encoding="utf-8")
        print(f"{time.time()-start:.1f} compiled {name}", flush=True)

    project.parallel_build(src, order, done, build, args.jobs)
    if hashes != project.fingerprints(project.sources(*roots)):
        raise ValueError("Inputs changed during build")
    print(f"Build verified {len(src)} modules", flush=True)
    if args.baseline or args.compile_only:
        return

    def save_report(key, text):
        (LIB / (key + ".txt")).write_text(text, encoding="utf-8", newline="\n")

    (LIB / "checks").mkdir(exist_ok=True)
    # Consumers are normal Lean modules. Bind the entire ordered set to
    # one source snapshot and invalidate the suffix on an interrupted run.
    stamp = hashlib.sha256(json.dumps([meta, hashes, inputs, tests],
                                     sort_keys=True).encode()).hexdigest()
    reuse_tests = args.resume
    for t in tests:
        dest = LIB / "checks" / (t + ".olean")
        receipt = LIB / "checks" / (t + ".json")
        report = LIB / (t + ".txt")
        name = "checks." + t
        if reuse_tests and receipt.exists() and dest.exists() and report.exists():
            old = json.loads(receipt.read_bytes())
            if (old.get("snapshot") == stamp and old.get("out") == objects(name)
                    and old.get("report") == sha(report)):
                print("rechecked output hashes", t, flush=True)
                continue
        if reuse_tests:
            for path in (LIB / "checks").glob("*.json"):
                if path.stem in tests[tests.index(t):]:
                    path.write_text("{}", encoding="utf-8")
            reuse_tests = False
        txt = run("-o", str(dest), f"checks/{t}.lean")
        if t == "PartitionExecutable" and "Checked 129 executable definitions and 8 negative controls" not in txt:
            raise ValueError("Missing executability report")
        if "sorryAx" in txt or "ofReduceBool" in txt:
            raise ValueError("Unexpected axiom in " + t)
        save_report(t, txt)
        receipt.write_text(json.dumps({"snapshot": stamp, "out": objects(name),
                                       "report": sha(report)}), encoding="utf-8")
        print("passed", t, flush=True)

    # Replay both graphs in a single fresh kernel, deduplicating imports.
    replay = (ROOT / "checks/ReplayThreeGlobal.lean").read_text(encoding="utf-8")
    token = "let st ← collectProject `ThreeGlobal {}"
    if replay.count(token) != 1:
        raise ValueError("Replay runner changed")
    collect = token + "\n  let st ← collectProject `" + TARGET + " st"
    runner = LIB / "ReplayPartitionRoot.lean"
    runner.write_text(replay.replace(token, collect), encoding="utf-8", newline="\n")
    txt = run("--run", str(runner))
    save_report("replay", txt)
    actual = [s.split()[1] for s in txt.splitlines() if s.startswith("replayed ")]
    expected = src
    if sorted(actual) != sorted(expected) or f"Passed {len(expected)} modules with " not in txt:
        raise ValueError("Unexpected project replay coverage")
    print(txt.splitlines()[-1], flush=True)

    # A second pass rechecks the body of every theorem under a fresh name
    # and rejects unexpected axioms in the entire combined project.
    bodies = (ROOT / "checks/ClassificationBodies.lean").read_text(encoding="utf-8")
    runner = LIB / "AllPartitionBodies.lean"
    # The consumers use ordinary imports, so include them here, where
    # all stored declarations and their transitive dependencies are available.
    if bodies.count("let roots := [`ThreeGlobal") != 1:
        raise ValueError("Theorem replay template changed")
    bodies = bodies.replace("let roots := [`ThreeGlobal", "let roots := [`checks,`ThreeGlobal")
    bodies = bodies.replace("unless data.constNames",
        'logInfo m!"Included {src}"\n    unless data.constNames')
    imports = ["import " + TARGET] + ["import checks." + t for t in tests]
    runner.write_text("\n".join(imports + [bodies]), encoding="utf-8", newline="\n")
    txt = run(str(runner))
    save_report("bodies", txt)
    visited = [s.split()[1] for s in txt.splitlines() if s.startswith("Included ")]
    if sorted(visited) != sorted(list(src) + ["checks." + t for t in tests]):
        raise ValueError("Unexpected theorem or consumer coverage")
    if "stored theorem bodies under distinct names" not in txt:
        raise ValueError("Missing body checks")
    print(txt.strip().splitlines()[-1], flush=True)
    if hashes != project.fingerprints(project.sources(*roots)) or any(
            sha(ROOT / p) != digest for p, digest in inputs.items()):
        raise ValueError("Inputs changed during verification")
    (LIB / "sources.json").write_text(json.dumps(dict(sorted((hashes | inputs).items())),
        indent=2) + "\n", encoding="utf-8", newline="\n")
    record = {"lean": tool, "roots": roots, "modules": len(src), "consumers": tests,
              "inputs": len(hashes | inputs), "sources_sha256": sha(LIB / "sources.json"),
              "replay": (LIB / "replay.txt").read_text(encoding="utf-8").splitlines()[-1],
              "bodies": txt.strip().splitlines()[-3:]}
    (LIB / "passed.json").write_text(json.dumps(record, indent=2) + "\n",
                                     encoding="utf-8", newline="\n")
    print("Verified", len(hashes | inputs), "source fingerprints.", flush=True)


if __name__ == "__main__":
    main()
