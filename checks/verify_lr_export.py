"""Replay selected LR results and their dependencies from an empty kernel.

Run after the LR build with the same Lake environment. The export is
temporary. Its report is written next to the local verification record.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from verify_classification_export import inspect_export
import verify_lr as lr

ROOTS = (["OrdinarySchubert.Partitions.LRExtremal." + s for s in
          ("all_inputs", "rows", "columns")] +
         ["OrdinarySchubert.Partitions.LRFull." + s for s in
          ("positive_iff", "incidence", "incidence_unique")] +
         ["ThreePlane.Compute.LR." + s for s in (
             "Pivot.algorithm_eq", "Pivot.positive", "Pivot.count_active", "Pivot.sharp",
             "Pivot.simultaneous", "Pivot.grouped_bits", "Pivot.split_bits",
             "Trace.combined", "Trace.candidates_le", "Margins.metric",
             "Slice.factor", "Product.coefficient_correct", "Profiles.criterion",
             "Positive.nonempty_iff", "Product.Hybrid.degree_batched",
             "Orbit.report_iff", "Orbit.symmetric", "Orbit.levels", "Orbit.rank",
             "Orbit.fromTwoStats_eq")])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=lr.LIB)
    parser.add_argument("--checker", default="leanchecker-paranoid",
                        choices=["leanchecker", "leanchecker-paranoid"])
    args = parser.parse_args()
    lr.LIB = lr.local_workspace(args.work_dir)
    record = lr.load(lr.LIB / "passed.json")
    lr.verify_record(record["sources_sha256"])
    env, tool = lr.environment()
    lr.require(record["lean"] == tool, "Different Lean version")
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, env=env).strip())
    exporter = shutil.which("leanexport", path=str(sysroot / "bin"))
    checker = shutil.which(args.checker, path=str(sysroot / "bin"))
    lr.require(exporter and checker, "Lean exporter or kernel checker missing")
    before = {f: lr.sha(lr.CHECKS / f) for f in
              ("verify_lr_export.py", "verify_classification_export.py")}
    with tempfile.TemporaryDirectory(prefix="lr-export-", dir=lr.LIB) as tmp:
        data = Path(tmp) / "roots.ndjson"
        print("Exporting", len(ROOTS), "theorems with all dependencies", flush=True)
        with data.open("wb") as output:
            subprocess.run([exporter, "checks.LRExtremal", "--", *ROOTS],
                           cwd=lr.ROOT, env=env, stdout=output, check=True)
        print("Checking bodies and axioms in", data.stat().st_size, "bytes", flush=True)
        report = inspect_export(data, ROOTS)
        expected = (lr.ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        lr.require(report["lean"]["version"] == expected, "Wrong Lean version")
        print("Replaying", report["theorems"], "theorems from an empty environment", flush=True)
        result = subprocess.run([checker, "--from-export", str(data)], env=env, check=True,
                                cwd=lr.ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8")
        print(result.stdout.strip(), flush=True)
        lr.require(lr.sha(data) == report["sha256"], "Export changed during verification")
        lr.require(all(lr.sha(lr.CHECKS / k) == v for k, v in before.items()), "Checker changed")
        lr.verify_record(record["sources_sha256"])
        lr.save(lr.LIB / "export.json", dict(export=report, checker=args.checker,
                sources_sha256=record["sources_sha256"], drivers=before, replay="passed",
                exporter_sha256=lr.sha(Path(exporter)), checker_sha256=lr.sha(Path(checker))))


if __name__ == "__main__":
    main()
