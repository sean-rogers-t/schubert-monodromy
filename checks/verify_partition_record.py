"""Check the archived partition evidence against the current sources.

Run python -B checks/verify_partition_record.py [--index]. This is a
consistency check only. Proof checking uses checks/verify_partitions.py.
"""
import argparse
import hashlib
import json
import re
import subprocess

import verify_three_global as project
import verify_partitions as run


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check_index(manifest):
    """Compare the exact Git blob bytes, including line endings."""
    git = subprocess.Popen(["git", "cat-file", "--batch"], cwd=project.ROOT,
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        for f, digest in sorted(manifest.items()):
            git.stdin.write((":" + f + "\n").encode("utf-8"))
            git.stdin.flush()
            header = git.stdout.readline().split()
            require(len(header) == 3 and header[1] == b"blob", f"Missing index entry {f}")
            data = git.stdout.read(int(header[2]))
            require(git.stdout.read(1) == b"\n", "Truncated Git output")
            require(hashlib.sha256(data).hexdigest() == digest, f"Changed index entry {f}")
    finally:
        git.stdin.close()
        git.stdout.close()
        git.wait()
    require(git.returncode == 0, "Cannot inspect index")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--index", action="store_true", help="also verify staged file bytes")
    args = ap.parse_args()
    root = project.ROOT
    record = root / "partition-evidence"
    summary = json.loads((record / "passed.json").read_bytes())
    manifest = record / "sources.json"
    hashes = json.loads(manifest.read_bytes())
    require(run.sha(manifest) == summary["sources_sha256"], "Changed source manifest")
    require(summary["roots"] == [run.BASE, run.TARGET], "Different project roots")
    modules = project.sources(*summary["roots"])
    project.order(modules, summary["roots"])
    require(len(modules) == summary["modules"], "Different project size")
    active = project.fingerprints(modules)
    tests = summary["consumers"]
    checks = root / "checks"
    expected = {p.stem for p in checks.glob("Partition*.lean")}
    expected.update(["ClassificationStatement", "ThreeGlobalRaw"])
    require(len(tests) == len(expected) and set(tests) == expected, "Changed consumer list")
    for f in [checks / (t + ".lean") for t in tests + ["ClassificationBodies"]] + [
            checks / "verify_partitions.py"]:
        active[project.key(f)] = run.sha(f)
    changed = [k for k in sorted(active.keys() | hashes.keys())
               if active.get(k) != hashes.get(k)]
    require(not changed, f"Changed build inputs {changed}")
    require(len(active) == summary["inputs"], "Different input count")
    ext = json.loads((record / "examples.json").read_bytes())
    paths = ["OptimalRectangle.lean", "ForgetEmpty.lean", "RectangleGrow.lean",
             "RectangleSearch.lean", "RectangleInverse.lean", "RunPartitions.lean",
             "ClassificationBodies.lean", "PartitionExecutable.lean",
             "run_partitions.py", "verify_partition_examples.py", "degree_limits.py"]
    more = {project.key(checks / f): run.sha(checks / f) for f in paths}
    require(ext["sources"] == more, "Changed supplemental example inputs")
    require(re.fullmatch(r"Rechecked [1-9]\d* stored theorem bodies under distinct names",
                         ext["bodies"][-1]), "Missing supplemental body check")
    require(ext["executable"] == "Checked 11 executable definitions and 8 negative controls",
            "Missing supplemental executable checks")
    require([out["outcome"] for out in ext["outputs"]] ==
            ["invalid", "zero", "positive", "positive", "positive", "polynomial"],
            "Missing example cases")
    require([out["group_order"] for out in ext["outputs"][3:5]] == [24, 48],
            "Incorrect degree-six example orders")
    diagnostic = (record / "PartitionExecutable.txt").read_text(encoding="utf-8")
    require(diagnostic.splitlines()[-1] ==
            "Checked 129 executable definitions and 8 negative controls",
            "Incomplete executable audit")
    if args.index:
        check_index(active | more)

    replay = (record / "replay.txt").read_text(encoding="utf-8")
    rows = re.findall(r"^replayed (\S+) (\d+)$", replay, re.M)
    require(sorted(k for k, _ in rows) == sorted(modules), "Incomplete module replay")
    total = sum(int(n) for _, n in rows)
    require(replay.splitlines()[-1] == summary["replay"] ==
            f"Passed {len(modules)} modules with {total} constant entries",
            "Different replay totals")
    bodies = (record / "bodies.txt").read_text(encoding="utf-8")
    seen = re.findall(r"^Included (\S+)$", bodies, re.M)
    require(sorted(seen) == sorted(list(modules) + ["checks." + t for t in tests]),
            "Incomplete theorem module coverage")
    parts = bodies.strip().splitlines()[-3:]
    require(parts == summary["bodies"], "Different theorem body results")
    line = re.fullmatch(r"Dependencies of every safe entry use axioms \[(.+)\]", parts[1])
    require(line and set(line[1].split(", ")) == {"Classical.choice", "propext", "Quot.sound"},
            "Unexpected axioms")
    require(re.fullmatch(r"Rechecked [1-9]\d* stored theorem bodies under distinct names",
                         parts[-1]), "Missing theorem recheck")
    print(f"Matched {len(active)} files, {len(modules)} modules, {len(tests)} consumers.")
    print(summary["replay"])
    print("\n".join(parts))
    print("Additional rectangle proofs:", ext["bodies"][-1])
    print(ext["executable"])
    print("Matched the six recorded command results and executable audit summary.")
    if args.index:
        print("Matched all recorded source bytes in the Git index.")


if __name__ == "__main__":
    main()
