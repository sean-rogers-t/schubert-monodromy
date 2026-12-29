"""Generate or audit the exhaustive 4x4 window comparison with Lean."""
import argparse
from collections import Counter
import json
from pathlib import Path
from verify_complexity_windows import multisets, solve, marks, allowed, packing, PRICES, require


def main():
    p = argparse.ArgumentParser()
    action = p.add_mutually_exclusive_group(required=True)
    action.add_argument("--emit", type=Path)
    action.add_argument("--check", type=Path)
    args = p.parse_args()
    jobs = list(multisets())
    if args.emit:
        args.emit.write_text(json.dumps(jobs), encoding="utf-8")
        return
    counts = Counter()
    with args.check.open(encoding="utf-8") as out:
        for labels, line in zip(jobs, out, strict=True):
            low = marks(4, 4, labels)
            a = allowed(4, 4, labels, PRICES, low)
            w = packing(a, 2 if len(labels)>3 else 3)
            require(json.loads(line) == [low, list(a), w], (line, labels, low, a, w))
            d, pairs = solve(4, 4, labels)
            counts["all"] += 1
            if d < 2:
                continue
            counts["degree > 1"] += 1
            require(all(c in a for c, _ in pairs) and 0 < len(pairs) <= w, labels)
            counts["single interval"] += w == 1
            counts["multiple orbits"] += len(pairs)>1
            counts["one orbit but undecided"] += len(pairs) == 1 and w>1
    require(list(counts.values()) == [12800, 7286, 7092, 14, 180], dict(counts))
    print("Matched every marked lower bound, candidate set and optimum interval count")
    print(dict(counts))


if __name__ == "__main__":
    main()
