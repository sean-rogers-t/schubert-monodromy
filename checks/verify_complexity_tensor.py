"""Rebuild the independent tensor fixture and test both orders of Pieri inversion.

Run python -B checks/verify_complexity_tensor.py from the project root.
--fixture prints the exact guards embedded in checks/ComplexityTensor.lean.
Compiling that Lean file checks both production tensors against the oracle.
The default Python check also tests larger boxes. Standard library only.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from textwrap import wrap


BEGIN = "-- Begin fixture from checks/verify_complexity_tensor.py"
END = "-- End generated fixture"
FIXTURE = [(0, 0), (0, 5), (4, 0), (1, 5), (2, 3), (3, 2), (3, 3)]
EXTRA = [(4, 3), (2, 6), (6, 2), (3, 4), (5, 3), (4, 4)]


def require(ok, witness):
    if not ok:
        raise ValueError(witness)


def fillings(x, z):
    """All ballot semistandard tableaux of z/x, grouped by their content.

    Record each word in row order, reading from the right. Superior and
    right neighbors have already been filled when a letter is chosen.
    """
    counts = Counter()
    if any(left > right for left, right in zip(x, z)):
        return counts
    cells = [(i, j) for i, (left, right) in enumerate(zip(x, z))
             for j in range(right - 1, left - 1, -1)]
    k = len(x)
    used = [0] * k
    word = {}

    def visit(pos):
        if pos == len(cells):
            counts[tuple(used)] += 1
            return
        i, j = cells[pos]
        above = word.get((i - 1, j), -1)
        right = word.get((i, j + 1), k - 1)
        for letter in range(above + 1, right + 1):
            if letter and used[letter - 1] <= used[letter]:
                continue
            word[i, j] = letter
            used[letter] += 1
            visit(pos + 1)
            used[letter] -= 1
            del word[i, j]

    visit(0)
    return counts


class Box:
    def __init__(self, k, m):
        self.k, self.m = k, m
        self.parts = [t[::-1] for t in combinations_with_replacement(range(m + 1), k)]
        self.n = comb(k + m, k)
        self.ix = {t: i for i, t in enumerate(self.parts)}
        require(len(self.ix) == len(self.parts) == self.n, (k, m, "enumeration"))
        self.layers = defaultdict(list)
        self.size = list(map(sum, self.parts))
        for i, d in enumerate(self.size):
            self.layers[d].append(i)
        self.prev = [self.neighbors(i, -1) for i in range(k)]
        self.up = [self.neighbors(i, 1) for i in range(k)]
        self.shift = [self.neighbors(i, -1, True) for i in range(1, k)]

    def neighbors(self, i, delta, transfer=False):
        links = []
        for t in self.parts:
            u = list(t)
            u[i] += delta
            if transfer:
                u[0] -= delta
            links.append(self.ix.get(tuple(u)))
        return links

    def oracle(self, x):
        out = [[0] * self.n for _ in self.parts]
        for j, z in enumerate(self.parts):
            for y, count in fillings(self.parts[x], z).items():
                out[self.ix[y]][j] = count
        return out

    def sweep(self, row):
        out = row.copy()
        for step in reversed(self.prev):
            for j, before in enumerate(step):
                if before is not None:
                    out[j] += out[before]
        return out

    def by_height(self, x):
        """Atlas schedule, including cells outside the proved cones."""
        n = self.n
        table = [[int(j == x) for j in range(n)] for _ in range(n)]
        visits = n * n
        for r in range(self.k):
            table = [self.sweep(row) for row in table]
            visits += (1 + self.k) * n * n
            for step in reversed(self.up[:r]):
                table = [row if hi is None else
                         [max(0, a - b) for a, b in zip(row, table[hi])]
                         for row, hi in zip(table, step)]
                visits += n * n
            new = []
            for y in self.parts:
                cut = self.ix[y[:r] + (0,) * (self.k - r)]
                d = self.size[x] + sum(y)
                new.append([v if d == b else 0 for v, b in zip(table[cut], self.size)])
            table = new
            visits += n * n
        return table, visits

    def by_area(self, x):
        """Independent recurrence. Remove the first row and solve by total area.

        For y=(t,w), Pieri applied to the padded tail gives a sum over all
        v=(a,q) of the same area, with w/q a horizontal strip. This factors
        by moving boxes from row 1 to rows k,...,2. Undo in reverse order.
        Only one sweep per distinct padded tail is needed.
        """
        n = self.n
        out = [[0] * n for _ in self.parts]
        out[0][x] = 1
        if not self.k:
            return out
        forward = {0: self.sweep(out[0])}
        for d in range(1, self.k * self.m - self.size[x] + 1):
            ys = self.layers[d]
            for j in self.layers[d + self.size[x]]:
                col = {i: forward[self.ix[self.parts[i][1:] + (0,)]][j] for i in ys}
                for step in self.shift:
                    col = {i: v - col.get(step[i], 0) for i, v in col.items()}
                    require(min(col.values()) >= 0, ("difference", x, d, j))
                for i, value in col.items():
                    out[i][j] = value
            for i in ys:
                if self.parts[i][-1] == 0:
                    forward[i] = self.sweep(out[i])
        require(len(forward) <= comb(self.k + self.m - 1, self.k - 1), len(forward))
        return out


def check(k, m, run):
    box = Box(k, m)
    n = box.n
    charge = (1 + sum(k + 2 + r for r in range(k))) * n**3
    require(charge <= (1 + k * (2*k + 2)) * n**3, (k, m, charge))
    digits = []
    visits = 0
    for x, left in enumerate(box.parts):
        oracle = box.oracle(x)
        if run:
            atlas, work = box.by_height(x)
            visits += work
            for method, got in (("height", atlas), ("area", box.by_area(x))):
                if got != oracle:
                    i, j = next((i, j) for i in range(n) for j in range(n)
                                if got[i][j] != oracle[i][j])
                    raise ValueError((method, k, m, left, box.parts[i], box.parts[j],
                                      got[i][j], oracle[i][j]))
        for i, row in enumerate(oracle):
            for j, v in enumerate(row):
                if box.size[x] + box.size[i] == box.size[j]:
                    require(0 <= v < 10, ("single-digit fixture", v))
                    digits.append(str(v))
                else:
                    require(v == 0, (k, m, left, i, j, v))
    # Exact-height transport revisits only the current source band. Projection
    # writes every compatible slot with y nonempty, plus one seed cell per x.
    heights = [sum(a > 0 for a in p) for p in box.parts]
    transport = n**2 * sum(k + 1 + r for r in heights if r < k)
    projection = len(digits) - sum(len(layer)**2 for layer in box.layers.values()) + n
    sparse = transport + projection
    width = comb(max(k-1, 0) + m, max(k-1, 0))
    require(sparse <= (2*k + 1) * n**2 * width, (k, m, sparse))
    if run:
        require(visits == charge, (k, m, visits, charge))
        print(f"{k}x{m}: {n**3} triples, max {max(digits)}, {visits} dense, {sparse} exact visits")
    if (k, m) == (3, 3):
        # Both tableau readings of the diagonal skew shape must survive.
        p = box.ix[(2, 1, 0)]
        require(box.oracle(p)[p][box.ix[(3, 2, 1)]] == 2, "multiplicity control")
    chunks = ",\n    ".join(f'"{line}"' for line in wrap("".join(digits), width=88))
    return f"#guard check {k} {m} {n} {charge} {sparse}\n  [ {chunks} ]"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", action="store_true")
    args = parser.parse_args()
    guards = [check(k, m, not args.fixture) for k, m in FIXTURE]
    block = "\n".join([BEGIN, *guards, END])
    if args.fixture:
        print(block)
        return
    lean = Path(__file__).with_name("ComplexityTensor.lean").read_text(encoding="utf-8")
    require(lean.count(BEGIN) == lean.count(END) == 1 and block in lean,
            "Regenerate the Lean guards with --fixture")
    for k, m in EXTRA:
        check(k, m, True)
    total = sum(comb(k+m, k)**3 for k, m in FIXTURE + EXTRA)
    print(f"Both recurrences match tableaux on {total} triples. Lean fixtures match.")


if __name__ == "__main__":
    main()
