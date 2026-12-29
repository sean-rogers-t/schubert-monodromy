"""Independent row subset and marked-row checks of the optional certificates."""
from functools import cache
from itertools import combinations, product
from collections import Counter
from verify_complexity_screen import require, multisets, solve

PRICES = [(1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (1, 4)]


@cache
def best(w, a, u, v):
    """Directly enumerate jumps, avoiding sorting and prefix formulas."""
    k = len(w)
    return max(sum(u*w[i] - (u+v)*sum(h not in s for h in range(i+1, k))
                   for i in s) for s in combinations(range(k), a))


def marks(k, m, rows):
    # Enumerate attainable (total loss, total length) without maximizing
    # or discarding any scores with a common loss.
    states = {(0, 0)}
    for p in rows:
        states = {(c+i, b+x) for c, b in states
                  for i, x in enumerate(reversed(p)) if c+i < k}
    return max([0] + [min(2*(k-c), k-m+b-c) for c, b in states])


def allowed(k, m, rows, prices, low):
    g = 2 if len(rows) > 3 else 3
    return tuple(a for a in range(low, k-g+1) if all(
        u*a*(m-k+a) <= v*a*(k-a) + sum(best(p, a, u, v) for p in rows)
        for u, v in prices))


def packing(s, g):
    return max(len(t) for a in range(len(s)+1) for t in combinations(s, a)
               if all(y-x >= g for x,y in zip(t, t[1:])))


def census():
    counts = Counter()
    examples = {}
    for labels in multisets():
        deg, pairs = solve(4, 4, labels)
        if deg < 2:
            continue
        counts["positive non-unit"] += 1
        g = 2 if len(labels) > 3 else 3
        low = marks(4, 4, labels)
        actual = set(a for a,_ in pairs)
        for name, bills, a in [("plain", PRICES[:1], 0), ("price", PRICES, 0),
                               ("lower", PRICES[:1], low), ("both", PRICES, low)]:
            centers = allowed(4, 4, labels, bills, a)
            require(actual.issubset(centers), (name, labels, actual, centers))
            ell = packing(centers, g)
            require(len(pairs) <= ell, (labels, pairs, centers))
            if ell == 1:
                counts[name] += 1
                if name != "plain" and packing(allowed(4,4,labels,PRICES[:1],0), g)>1:
                    examples.setdefault(name, (labels,deg,centers,low))
    print(counts, examples)
    require(counts["plain"] == 4919, counts)

def tall():
    for k, b in product(range(5, 12), (2, 3, 4, 7)):
        w = k*(2*b+k)
        m = 2*w+1
        r = (k-3)//2
        s = k-3-r
        n = 3+(k-3)*(w+1-2*b)
        labels = [(w,)*(k-h)+(0,)*h for h in (r, s)]
        labels += [(1,)+(0,)*(k-1)]*n + [(2,)*(k-3)+(0,)*3]*b
        require(sum(map(sum, labels)) == k*m, (k, b))
        cut = min(2*(k-r-s), k-m+2*w-r-s)
        plain = allowed(k, m, labels, [(1,0)], 0)
        precise = allowed(k, m, labels, [(1,0),(1,2*b)], cut)
        require(0 in plain and 2 in plain and cut == 2 and precise == (2,), (k, b))
    print("28 tall cases, basic screen fails and dual constraints leave only 2")


if __name__ == "__main__":
    census()
    tall()
