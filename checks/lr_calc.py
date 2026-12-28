"""Run the Lean monodromy calculator against a verified LR build.

Examples after verification, in the repository root:
    lake env python -B checks/lr_calc.py --file problems.json
    lake env python -B checks/lr_calc.py --orbits --file problems.json
One positional JSON argument or stdin is also accepted.
"""
from __future__ import annotations

import argparse
import contextlib
from pathlib import Path
import subprocess
import sys

import verify_lr as lr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=lr.LIB,
                        help="directory used by checks/verify_lr.py")
    parser.add_argument("--orbits", action="store_true",
                        help="report ordered-pair orbits and test full symmetry")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--file", type=Path, help="read a JSON problem or array from this file")
    source.add_argument("problem", nargs="?", help="JSON problem or array, defaults to stdin")
    args = parser.parse_args()
    lr.LIB = lr.local_workspace(args.work_dir)
    if not (lr.LIB / "passed.json").is_file():
        parser.error("No verified build found. Run checks/verify_lr.py or supply --work-dir.")
    with contextlib.redirect_stdout(sys.stderr):
        lr.verify_record(None)
        env, tool = lr.environment()
        lr.require(lr.load(lr.LIB / "passed.json")["lean"] == tool, "Different Lean version")
    cmd = ["lean", *lr.FLAGS, "--run", "checks/run_lr.lean"]
    if args.orbits:
        cmd.append("--orbits")
    if args.file is not None:
        cmd.extend(["--file", str(args.file.resolve())])
    else:
        cmd.append(args.problem if args.problem is not None else "-")
    return subprocess.run(cmd, env=env, cwd=lr.ROOT).returncode


if __name__ == "__main__":
    sys.exit(main())
