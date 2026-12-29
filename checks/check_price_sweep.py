"""All nonnegative row prices for the left Euler constraint.

This is an independent implementation of a written bound, with checks
against signed subset enumeration. Rows are zero-padded partitions.
"""
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
from math import comb
from random import Random

from verify_complexity_screen import multisets, rectangle, require
from verify_complexity_windows import allowed, marks


def crossings(a, b):
    left = a[0]*b[1]
    right = b[0]*a[1]
    return (left>right) - (left<right)


def price_sweep(k, m, parts):
    base = [comb(k, 2)-comb(k-a, 2) for a in range(k+1)]
    x = [-len(parts)*s-a*(m-k+a) for a,s in enumerate(base)]
    y = [-len(parts)*s+a*(k-a) for a,s in enumerate(base)]
    events = []
    positions = []
    for i, p in enumerate(parts):
        w = [p[j]+j for j in range(k)]
        perm = sorted(range(k), key=lambda j: (w[j], j), reverse=True)
        pos = [0]*k
        intercept = slope = 0
        for a,j in enumerate(perm, start=1):
            pos[j] = a
            intercept += w[j]
            slope += j
            x[a] += intercept
            y[a] += slope
        positions.append(pos)
        for j in range(k):
            for l in range(j+1, min(k,j+p[j]+1)):
                v = w[j]-w[l]
                if v>0:
                    events.append((v,l-j,i,j,l))

    # Stable order matters for three lines crossing at once.
    events.sort(key=cmp_to_key(crossings))
    ok = [i>=0 for i in x]
    for v,u,i,j,l in events:
        pos = positions[i]
        a = pos[j]
        require(pos[l] == a+1, ("nonadjacent", i, pos, j, l, u, v))
        if u*x[a]+v*y[a] < 0:
            ok[a] = False
        pos[j], pos[l] = pos[l], pos[j]
        x[a] -= v
        y[a] += u
    require(all(y[a] == a*(k-a) for a in range(k+1)), ("final ray", y))
    return tuple(a for a,good in enumerate(ok) if good)


def oracle(k, m, parts):
    """No event order, sorting of row scores or incremental updates."""
    rates = {Fraction(0)}
    for p in parts:
        for i,j in combinations(range(k), 2):
            t = Fraction(p[i]-p[j], j-i)-1
            if t>0:
                rates.add(t)
    ordered = sorted(rates)
    rates.update((x+y)/2 for x,y in zip(ordered,ordered[1:]))
    rates.add(ordered[-1]+3)
    from verify_complexity_windows import best
    return tuple(a for a in range(k+1) if all(
        sum(best(p,a,t.denominator,t.numerator) for p in parts)
        +t.numerator*a*(k-a) >= t.denominator*a*(m-k+a) for t in rates))

def check():
    count = 0
    for p in multisets():
        s = price_sweep(4,4,p)
        require(s == oracle(4,4,p), ("4x4", p, s))
        low = marks(4,4,p)
        top = 1 if len(p)<=3 else 2
        short = tuple(a for a in s if low <= a <= top)
        require(short == allowed(4,4,p,[(1,0),(3,1),(2,1)],low), ("pruned", p))
        count += 1
    print("All-price comparison and pruned price list verified on", count, "balanced 4x4 problems")
    rng = Random(21031)
    count = 0
    for k in range(1,8):
        m = k+2
        parts = rectangle(k,m)
        tied = tuple(2*(k-1-j) for j in range(k))
        for p in [(tied,)*3] + [tuple(rng.choices(parts,k=rng.randrange(1,9))) for _ in range(70)]:
            width = max(m, max(x[0] for x in p))
            require(price_sweep(k,width,p)==oracle(k,width,p), ("random",k,p))
            count += 1
    print("All-price sparse checks including simultaneous crossings", count)


if __name__ == "__main__":
    check()
