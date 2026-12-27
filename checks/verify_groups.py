"""Compare full group predictions to the published Gr(4,9) Frobenius data.

Obtain Raw_data.txt from the authors' archive and pass its path:
https://franksottile.github.io/research/stories/GIVIX/Williams/Raw_data.txt
    python -B checks/verify_groups.py path/to/Raw_data.txt

No network calls. No group predictions enter the cycle data. Observed
cycle types test compatibility only. Sample frequencies do not prove a group.
"""

import ast
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import sys

if __package__:
    from .schubert_group import classify
else:
    from schubert_group import classify

EXPECTED = {
    ((2, 1), (2, 1)): 99,
    ((2, 1), (3, 1)): 20,
    ((3, 1), (2, 1)): 25,
    ((5, 1), (2, 1)): 9,
    ((4, 2),): 1,
}


def elements(levels):
    """Enumerate small permutation groups, independently of the formulas for order."""
    if not levels:
        yield (0,)
        return
    (n, j), *rest = levels
    letters = range(n)
    index = {a: i for i, a in enumerate(combinations(letters, j))}
    local = [
        tuple(index[tuple(sorted(s[x] for x in a))] for a in index) for s in permutations(letters)
    ]
    for q in elements(rest):
        for fiber in product(local, repeat=len(q)):
            yield tuple(i * len(index) + x for i, p in zip(q, fiber, strict=True) for x in p)


def cycle_type(perm):
    remaining = set(range(len(perm)))
    sizes = []
    while remaining:
        x = next(iter(remaining))
        count = 0
        while x in remaining:
            remaining.remove(x)
            x = perm[x]
            count += 1
        sizes.append(count)
    return tuple(sorted(sizes, reverse=True))


@cache
def histogram(levels):
    return Counter(map(cycle_type, elements(levels)))


def records(raw):
    problem = None
    for line in raw.decode("ascii").splitlines():
        if line.startswith("["):
            if problem is not None:
                yield problem, samples
            problem = ast.literal_eval(line)
            samples = Counter()
        elif line.strip():
            cycles, count = line.split("|")
            samples[tuple(map(int, cycles.split(",")))] += int(count)
    if problem is not None:
        yield problem, samples


def main(path):
    raw = Path(path).read_bytes().replace(b"\r\n", b"\n")
    print("LF-normalized SHA-256", sha256(raw).hexdigest())
    groups = Counter()
    seen = set()
    exact = unique = samples = 0
    maximum = 0
    for (d, *flags), data in records(raw):
        partitions = tuple(
            sorted(tuple(5 + j - p for j, p in enumerate(flag, 1)) for flag in flags)
        )
        group = classify(4, 5, partitions)
        if group.degree != d or group.levels not in EXPECTED or partitions in seen:
            raise AssertionError((group, d, partitions))
        seen.add(partitions)
        groups[group.levels] += 1
        counts = histogram(group.levels)
        if group.order != counts.total() or not data.keys() <= counts.keys():
            raise AssertionError((group, data, counts))
        samples += data.total()
        exact += data.keys() == counts.keys()
        possible = [levels for levels in EXPECTED if data.keys() <= histogram(levels).keys()]
        unique += possible == [group.levels]
        gap = (
            sum(abs(data[c] / data.total() - num / counts.total()) for c, num in counts.items()) / 2
        )
        maximum = max(maximum, gap)
    if groups != EXPECTED:
        raise AssertionError(groups)
    for levels, count in EXPECTED.items():
        print(levels, "group order", histogram(levels).total(), "problems", count)
    print("problems", len(seen), "samples", samples)
    print("exact support", exact, "unique among five by inclusion", unique)
    print("largest total variation distance", maximum)


if __name__ == "__main__":
    main(sys.argv[1])
