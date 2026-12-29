"""Supplemental price cutoff and example against a verified LR build.

From the project root run lake env python -B checks/check_price_proof.py --work-dir PATH
"""
import argparse
import os
import verify_complexity as cost
from pathlib import Path
import shutil
import subprocess
import tempfile

import verify_lr as lr
from verify_classification_export import inspect_export


ROOTS = ["ThreePlane.Compute.LR.Separation.Saving." + n for n in (
    "suffix_rebate", "rebateAt_nonneg", "admissible_of_suffix", "admissible_of_high",
    "admissible_of_gap", "admissible_before_gap", "admissible_vertical", "prune_iff")]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    args = p.parse_args()
    lr.LIB = lr.local_workspace(args.work_dir)
    info = cost.plan()
    env, version = lr.environment()
    cost.revalidate(info, version)
    example = lr.CHECKS / "PriceExample.lean"
    test_pin = lr.sha(example)
    source = lr.CHECKS / "PriceLimit.lean"
    pin = lr.sha(source)
    with tempfile.TemporaryDirectory(prefix="lr-price-", dir=lr.LIB) as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        out = Path(tmp) / "checks" / "PriceLimit.olean"
        out.parent.mkdir()
        audit = lr.run(env, "-o", str(out), str(source))
        audit += lr.run(env, str(example))
        print(audit, flush=True)
        lr.require("degree 60, one interval" in audit, "Missing executable example")
        system = Path(subprocess.check_output(
            ["lean", "--print-prefix"], text=True, env=env).strip()) / "bin"
        exe = shutil.which("leanexport", path=str(system))
        chk = shutil.which("leanchecker-paranoid", path=str(system))
        lr.require(exe and chk, "Missing checker")
        data = Path(tmp) / "price.ndjson"
        with data.open("wb") as f:
            subprocess.run([exe, "checks.PriceLimit", "--", *ROOTS],
                           env=env, stdout=f, check=True)
        export = inspect_export(data, ROOTS)
        subprocess.run([chk, "--from-export", str(data)], env=env, check=True)
        lr.require(lr.sha(source) == pin and lr.sha(data) == export["sha256"], "Changed input")
        lr.require(test_pin == lr.sha(example) and cost.plan() == info, "Input changed")
        cost.revalidate(info, version)
        if args.output:
            lr.save(args.output, dict(export=export, compiler=version, replay="passed",
                                     source_sha256=pin, audit=audit, example_sha256=test_pin,
                                     base=lr.fingerprint(info.hashes),
                                     exporter_sha256=lr.sha(Path(exe)),
                                     checker_sha256=lr.sha(Path(chk))))
        print("Replayed", len(ROOTS), "roots with", export["theorems"], "theorems")


if __name__ == "__main__":
    main()
