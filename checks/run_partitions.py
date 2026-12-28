"""Run either Lean calculator using the isolated partition build.

From the repository root with pinned dependencies already built, use
    lake env python -B checks/verify_partitions.py --compile-only
    lake env python -B checks/run_partitions.py 4 4 '[[2,2],[2,2],[2,2],[2,2]]'

This adapter contributes no mathematical computation. Keep inputs and
artifacts synchronized after source changes as explained in PartitionChecks.
"""
import os
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parents[1]
    built = root / ".lake" / "partition-check"
    if not (built / "ThreeGlobal" / "ExchangeResolventAction.olean").exists():
        sys.exit("Build the Lean partition modules first. See docs/PartitionChecks.md.")
    if not os.environ.get("LEAN_PATH"):
        sys.exit("Run under lake env. See docs/PartitionChecks.md.")
    search = os.pathsep.join([str(built), os.environ["LEAN_PATH"]])
    cmd = ["lean", "-j1", "-DwarningAsError=true", "--run",
           "checks/RunPartitions.lean", *sys.argv[1:]]
    return subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=search)).returncode


if __name__ == "__main__":
    sys.exit(main())
