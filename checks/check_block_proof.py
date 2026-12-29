"""Independent clean verification of the two-block coefficient recurrence.

From the project root run lake env python -B checks/check_block_proof.py
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

import verify_lr as lr
from verify_classification_export import inspect_export


ROOTS = ["BlockRecurrence." + n for n in (
    "c_card", "moment", "recurrence", "boundary", "progress", "evaluate_eq",
    "Quadratic.recurrence", "Quadratic.boundary", "Quadratic.progress", "Quadratic.run_eq")]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    source = lr.CHECKS / "BlockRecurrence.lean"
    pin = lr.sha(source)
    with tempfile.TemporaryDirectory(prefix="lr-words-") as tmp:
        lr.LIB = Path(tmp)
        out = lr.LIB / "checks" / "BlockRecurrence.olean"
        out.parent.mkdir()
        env, version = lr.environment()
        audit = lr.run(env, "-o", str(out), str(source))
        print(audit, flush=True)
        system = Path(subprocess.check_output(
            ["lean", "--print-prefix"], text=True, env=env).strip()) / "bin"
        exe = shutil.which("leanexport", path=str(system))
        chk = shutil.which("leanchecker-paranoid", path=str(system))
        lr.require(exe and chk, "Missing checker")
        data = lr.LIB / "words.ndjson"
        with data.open("wb") as f:
            subprocess.run([exe, "checks.BlockRecurrence", "--", *ROOTS],
                           env=env, stdout=f, check=True)
        export = inspect_export(data, ROOTS)
        subprocess.run([chk, "--from-export", str(data)], env=env, check=True)
        lr.require(lr.sha(source) == pin and lr.sha(data) == export["sha256"], "Changed input")
        if args.output:
            lr.save(args.output, dict(export=export, compiler=version, replay="passed",
                                     source_sha256=pin, audit=audit,
                                     exporter_sha256=lr.sha(Path(exe)),
                                     checker_sha256=lr.sha(Path(chk))))
        print("Replayed", len(ROOTS), "roots with", export["theorems"], "theorems")


if __name__ == "__main__":
    main()
