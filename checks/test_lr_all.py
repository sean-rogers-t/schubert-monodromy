"""Reproduce the numerical tests against the fixed LR verification build.

Use lake env python -B checks/test_lr_all.py [--work-dir ...] from the
repository root. The build is read only. Does not compile project modules.
"""

import argparse
from pathlib import Path
import subprocess
import sys

import verify_lr as lr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=lr.LIB)
    parser.add_argument("--arithmetic-only", action="store_true")
    args = parser.parse_args()
    lr.LIB = lr.local_workspace(args.work_dir)
    if not args.arithmetic_only:
        record = lr.load(lr.LIB / "passed.json")
        lr.verify_record(record["sources_sha256"])
        env, tool = lr.environment()
        lr.require(tool == record["lean"], "Different Lean version")
    else:
        env = None

    def execute(*params, isolated=True):
        flags = ["-I"] if isolated else []
        command = [sys.executable, *flags, "-X", "utf8", "-B", *params]
        out = subprocess.check_output(command, cwd=lr.ROOT, env=env, encoding="utf-8")
        return out.rstrip()

    for name in ("independent", "profiles", "signed", "live", "meet", "metric",
                 "creation", "range", "pivot"):
        script = "checks/verify_lr_" + name + ".py"
        print(">", script, flush=True)
        print(execute(script), flush=True)
        if name in {"meet", "metric", "creation"}:
            control = "LR" + name.title() + ".lean"
            generated = execute(script, "--guards")
            saved = (lr.CHECKS / control).read_text(encoding="utf-8").rstrip()
            lr.require(generated == saved, "Different generated " + control)
            print("Matched generated", control, flush=True)
    print("> partition_fixtures", flush=True)
    print(execute("-m", "checks.partition_fixtures", isolated=False), flush=True)
    if not args.arithmetic_only:
        print("> test_lr_cli.py", flush=True)
        print(execute("checks/test_lr_cli.py"), flush=True)
        lr.require(lr.fingerprint(lr.plan(record["fresh"]).hashes) == record["sources_sha256"],
                   "Inputs changed during tests")
    print("All requested comparisons passed.")


if __name__ == "__main__":
    main()
