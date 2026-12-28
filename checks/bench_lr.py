"""Repeat the interpreted Lean timings and check all four large degrees by convolution.

Run in the same environment as checks/test_lr_all.py. Verification and
imports are outside the timed intervals. Results depend on the machine.
"""
from __future__ import annotations

import argparse
import math
from pathlib import Path
import statistics

import verify_lr as lr


def expected(h):
    # After removing the pivot the 32 very wide rows contribute 32
    # geometric series through grade h. The first difference cancels
    # one series. Expand the three short rows with positive coefficients.
    return sum(math.comb(h-i-j-z+30, 30) for i in range(3) for j in range(8)
               for z in range(41) if i+j+z <= h)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=lr.LIB)
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    lr.require(args.runs > 0, "Need a positive repeat count")
    lr.LIB = lr.local_workspace(args.work_dir)
    lr.verify_record(None)
    env, version = lr.environment()
    lr.require(version == lr.load(lr.LIB / "passed.json")["lean"], "Unexpected compiler")
    samples = []
    for r in range(args.runs):
        lines = lr.run(env, "--run", "checks/bench_lr.lean").strip().splitlines()
        lr.require(len(lines) == 8, "Missing measurements")
        print("Trial", r+1)
        print(*lines, sep="\n", flush=True)
        for line, h in zip(lines[:4], (41, 410, 4100, 41000), strict=True):
            row = dict(item.split("=") for item in line.split())
            lr.require(int(row["h"]) == h and int(row["degree"]) == expected(h),
                       "Independent convolution disagrees")
            lr.require(row["pivot"] == "210", "Different predicted pivot charge")
        samples.append([[int(x.split("=")[1]) for x in line.split()[-2:]] for line in lines])
    print("Medians in microseconds in input order")
    for rows in zip(*samples, strict=True):
        print(*(statistics.median(col) for col in zip(*rows, strict=True)))
    print("All measurements and independent degrees checked.")


if __name__ == "__main__":
    main()
