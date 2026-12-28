"""Check the archived LR run against this tree without executing Lean.

Also validates the numerical-test evidence and its separate driver.
Pass --index to check an already staged set of Git blobs as well.
Use checks/verify_lr.py --fresh to repeat the proof verification.
"""
import argparse
import re

import verify_lr as lr
from verify_lr import require

PIN = "6c1a80212f452ac47b58c9e705df9f714df6e7727b0594b6db16702b69f6cf42"
SUPPLEMENT = "8ba0eb9cfb616c9c9df87c4251a0b5e4de8b661df4a22ae9f72cee7a158b6ef1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", action="store_true")
    args = parser.parse_args()
    archive = lr.ROOT / "lr-evidence"
    lr.LIB = archive
    require(lr.sha(archive / "supplement.json") == SUPPLEMENT, "Changed evidence index")
    extra = lr.load(archive / "supplement.json")
    require(set(extra) == {"lr-evidence/export.json", "checks/lr_calc.py", "checks/lr_examples.json", "lr-evidence/examples.json",
                           "checks/bench_lr.py", "checks/bench_lr.lean", "lr-evidence/bench.txt",
                           "lr-evidence/orbits.json", "checks/verify_lr_export.py",
                           "checks/verify_classification_export.py", "checks/test_lr_alternate.cjs", "lr-evidence/alternate.txt",
                           "lr-evidence/comparisons.txt", "lr-evidence/passed.json"},
            "Missing auxiliary evidence")
    for name, sha in extra.items():
        require(lr.sha(lr.ROOT / name) == sha, "Changed " + name)
    record = lr.load(archive / "passed.json")
    lr.check_compiler(record["lean"])
    require(record["fresh"] and not record["seeded"], "Unexpected seeded build")
    info = lr.plan(True)
    require(lr.fingerprint(info.hashes) == PIN == lr.sha(archive / "sources.json"),
            "Verification inputs changed")
    require(record["entries"] == lr.ENTRIES, "Different executable roots")
    require(record == lr.evidence(info, record["lean"], lr.ENTRIES), "Different reports")
    require(set(lr.load(archive / "artifacts.json")) == set(info.files), "Missing receipts")
    numerical = (archive / "comparisons.txt").read_text(encoding="utf-8")
    counts = re.findall(r"^Matched (\d+) JSON responses( --orbits)? including", numerical, re.M)
    require(len(counts) == 2 and counts[0][0] == counts[1][0] and counts[0][1] == ""
            and counts[1][1] == " --orbits", "Missing CLI comparisons")
    require(numerical.rstrip().endswith("All requested comparisons passed."),
            "Incomplete test run")
    import verify_lr_export as export
    replay = lr.load(archive / "export.json")
    require(replay["sources_sha256"] == PIN and replay["replay"] == "passed"
            and replay["export"]["roots"] == export.ROOTS
            and replay["export"]["axioms"] == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected export")
    print("Matched export replay of", len(export.ROOTS), "roots and",
          replay["export"]["theorems"], "theorem bodies including dependencies")
    if args.index:
        from verify_partition_record import check_index
        blobs = {lr.project.key(p): lr.sha(p) for p in archive.iterdir() if p.is_file()}
        check_index({**info.hashes, **extra, **blobs})
    print("Matched", len(info.hashes), "inputs and records for", len(info.files), "modules")
    print(*record["replay"], *record["bodies"], record["executable"], sep="\n")
    print("Matched both CLI reports on", counts[0][0], "problems per mode.")
    print("Archive consistency only. No proof objects were loaded.")


if __name__ == "__main__":
    main()
