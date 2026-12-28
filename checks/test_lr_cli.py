"""Test the public JSON boundary against an earlier, independent LR implementation.

Run in the repository root with the verified build + packages on LEAN_PATH.
This is a cross-implementation test. The geometric argument is shared.
"""

from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from verify_lr_pivot import chains
from schubert_group import classify
from schubert_profiles import solve as profiles


def cases():
    # The first square beyond the low-rank theorem. Use all unordered
    # quadruples of nonempty labels, with labels kept separate.
    parts = [tuple(i for i in reversed(xs) if i)
             for xs in combinations_with_replacement(range(5), 4)
             if 1 <= sum(xs) <= 13]
    for p in combinations_with_replacement(parts, 4):
        if sum(map(sum, p)) == 16:
            yield 4, 4, p
    # Nearest-neighbor reductions with both orders of the same factors.
    for k, m, p in [
        (4, 6, [[2, 2, 2], [1], [4]] * 2 + [[1], [1]]),
        (4, 6, [[1, 1, 1], [2], [5]] * 2 + [[2], [2]]),
        (4, 5, [[4, 2], [4, 1], [2, 1, 1], [1, 1, 1], [1], [1]]),
        (6, 6, [[2, 2], [2, 2], [5], [1, 1, 1, 1, 1]] * 2),
        (6, 6, [[1]] * 4 + [[4, 4]] * 2 + [[2, 2, 2, 2]] * 2),
        (6, 6, [[3, 3, 3, 0]] * 4),
    ]:
        yield k, m, p
        yield m, k, [[sum(x > j for x in u) for j in range(m)] for u in reversed(p)]
        yield k, m, [[], *p, [0] * k]


def response(d, levels):
    if d == 0:
        return {"outcome": "zero", "degree": "0"}
    return {"outcome": "positive", "degree": str(d),
            "inner_first": [[str(n), str(j)] for n, j in levels]}


def report(centers, symmetric):
    xs = sorted(set(centers))
    out = {"intersection_dimensions": list(map(str, xs)),
           "ordered_pair_orbits": str(len(xs)), "outcome": "positive" if xs else "zero"}
    if xs:
        out["full_symmetric"] = symmetric
    return out


def main():
    if sys.argv[1:] not in ([], ["--oracle-only"]):
        raise SystemExit("usage: test_lr_cli.py [--oracle-only]")
    inputs, answers, orbits = [], [], []
    kinds = Counter()
    for k, m, p in cases():
        g = classify(k, m, p)
        inputs.append({"k": k, "m": m, "partitions": p})
        answers.append(response(g.degree, g.levels))
        d, ps = profiles(k, m, p)
        if d != g.degree or len(ps) != sum(j for _, j in g.levels):
            raise AssertionError((p, g, ps))
        orbits.append(report([k, *(t for t, _ in ps)] if d else [], g.symmetric))
        kinds[(g.degree, g.levels)] += 1
    if len(inputs) != 3094+18:
        raise AssertionError(len(inputs))
    for d, levels in [(6, ((4, 2),)), (6, ((3, 1), (2, 1))), (6, ((2, 1), (3, 1))),
                      (12, ((2, 1), (4, 2))), (12, ((4, 2), (2, 1))), (20, ((6, 3),))]:
        if not kinds[d, levels]:
            raise AssertionError((d, levels))
    print(len(inputs), "small problems,", len(kinds), "distinct answers including empty,",
          sum(count for (d, _), count in kinds.items() if d > 1), "degrees > 1", flush=True)
    # Skew chains independently check all eligible small gap multisets,
    # with varying full columns, repeated weights and the transposed input.
    for n in range(8):
        for gaps in combinations_with_replacement(range(6), n):
            if sum(gaps) % 2:
                continue
            plain = [(x+i%3, i%3) for i, x in enumerate(gaps)]
            m = sum(x+y for x, y in plain)//2
            if any(x > m for x, _ in plain):
                continue
            d, _ = chains(plain)
            dual = [([2]*y+[1]*(x-y)) for x, y in plain]
            for k, w, p in ((2, m, plain), (m, 2, dual)):
                inputs.append({"k": k, "m": w, "partitions": p})
                answers.append(response(d, [(d, 1)] if d > 1 else []))
                orbits.append(report([] if not d else [k] if d == 1 else [k-2,k], True))
    print(len(inputs)-3112, "additional two-row and two-column inputs", flush=True)
    if sys.argv[1:]:
        return
    # Direct closed forms for the adaptive branches, including large JSON numbers.
    a = 10**120
    for w, l, d in [(2*a, [a]*4, a+1), (a+1, [a, a, 1, 1], 2),
                    (a, [a, a], 1)]:
        inputs.append({"k": 2, "m": w, "partitions": [[x] for x in l]})
        answers.append(response(d, [(d, 1)] if d > 1 else []))
        orbits.append(report([2] if d == 1 else [0, 2], True))
    inputs.append({"k": 2, "m": 2*a+2, "partitions": [[2*a+2], [a+1, a+1]]})
    answers.append(response(0, []))
    orbits.append(report([], None))
    inputs.append({"k": 4, "m": 3, "partitions": [[2], [3, 4]]})
    answers.append({"outcome": "invalid", "failure": {"test": "increase", "label": "1",
                    "rows": ["0", "1"], "values": ["3", "4"]}})
    orbits.append(answers[-1])
    inputs.append({"k": 2, "m": 2*a+2, "partitions": [[3*a], [a], [4]]})
    answers.append({"outcome": "invalid", "failure": {"test": "width", "label": "0",
                    "row": "0", "actual": str(3*a), "maximum": str(2*a+2)}})
    orbits.append(answers[-1])
    tail = [10**160+i for i in range(1, 33)] + [2, 7, 40]
    wide = [(x, 0) for x in [sum(tail)-82, *tail]]
    d, _ = chains(wide)
    inputs.append({"k": 2, "m": sum(tail)-41, "partitions": wide})
    answers.append(response(d, [(d, 1)]))
    orbits.append(report([0, 2], True))
    compare(inputs, answers)
    compare(inputs, orbits, "--orbits")


def compare(inputs, answers, *flags):
    proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--run", "checks/run_lr.lean", *flags, "-"],
                          cwd=HERE.parent, input=json.dumps(inputs), capture_output=True,
                          text=True, encoding="utf-8")
    if proc.returncode:
        raise SystemExit(proc.stderr + proc.stdout[:500])
    got = json.loads(proc.stdout)
    if len(got) != len(inputs):
        raise AssertionError(f"wrong batch length {len(got)}")
    for example, want, value in zip(inputs, answers, got, strict=True):
        if value != want:
            raise AssertionError((example, want, value))
    print("Matched", len(inputs), "JSON responses", *flags, "including both nested orders")


if __name__ == "__main__":
    main()
