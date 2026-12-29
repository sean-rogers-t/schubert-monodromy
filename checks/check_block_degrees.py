"""Two-block family from docs/LRComplexityLower.md. Integer arithmetic only.

This is a check of a written theorem. Neither the family theorem nor this
standalone calculation has been verified as Lean code.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod


def exact(n, d):
    q, r = divmod(n, d)
    if r:
        raise ArithmeticError((n, d))
    return q


def vectors(total, r):
    if r == 1:
        yield (total,)
        return
    for a in range(total, -1, -1):
        for t in vectors(total-a, r-1):
            yield (a, *t)


def mons(r):
    return [tuple(int(i == s) + int(i == t) for i in range(r))
            for s,t in combinations_with_replacement(range(r), 2)]


def coefficients(r, b):
    """All coefficients of h_2^b in descending order of the first exponent."""
    terms = mons(r)
    top = terms[0]
    c = {}
    for a in vectors(2*b, r):
        if a[0] == 2*b:
            c[a] = 1
            continue
        value = 0
        for beta in terms[1:]:
            prev = tuple(a[j]+top[j]-beta[j] for j in range(r))
            if min(prev) >= 0:
                value += (a[0]+2-(b+1)*beta[0])*c[prev]
        c[a] = exact(value, 2*b-a[0])
    return c


def powering(r, b):
    """Independent check by naive repeated convolution."""
    c = {(0,) * r: 1}
    terms = mons(r)
    for _ in range(b):
        nxt = Counter()
        for a, v in c.items():
            for e in terms:
                nxt[tuple(x+y for x,y in zip(a,e))] += v
        c = nxt
    return c


def dims(k, q, b):
    if k < 5 or b < 2 or not 0 < q < k-2:
        raise ValueError("Require k >= 5, 1 <= q <= k-3, B >= 2")
    p = k-2-q
    w = k*(2*b+k)
    v = w-2-2*b
    return p, w, v, (k-2)*v+2*b


def residual(k, q, b, coeffs=None):
    p, _, v, n = dims(k, q, b)
    f = [1]
    for i in range(1, n+k):
        f.append(f[-1]*i)
    if coeffs is None:
        coeffs = coefficients(k-2, b)
    result = 0
    for a, c in coeffs.items():
        num, den = f[n], 1
        for seq in (a[:p], a[p:]):
            x = [v+z+len(seq)-1-i for i,z in enumerate(seq)]
            num *= prod(s-t for i,s in enumerate(x) for t in x[i+1:])
            den *= prod(f[z] for z in x)
        result += c*exact(num, den)
    return result


def hookFinish(width, shape):
    """Complement and count singleton completions by the hook formula."""
    a = tuple(width - x for x in reversed(shape))
    return exact(factorial(sum(a)), prod(
        row-j+sum(z>j for z in a[i+1:]) for i,row in enumerate(a) for j in range(row)))


def tableau(k, q, b, full):
    """Direct, independent LR expansion with the large rectangles first."""
    from schubert_profiles import _multiply, _binary
    p, w, _, n = dims(k, q, b)
    h, m = (k, 2*w+2) if full else (k-2, 2*w-2)
    z = 2 if full else 0
    factors = [(w,)*(p+z), (w,)*(q+z)]
    if full:
        factors += [(1,)*(k-1)]*4
    factors += [(2,)*(k-3)]*b
    acc = {(0,)*h: 1}
    for x in factors:
        acc = _multiply(m, acc, x+(0,)*(h-len(x)))
        _binary.cache_clear()
    if not acc or any(h*m-sum(x)!=n for x in acc):
        raise ArithmeticError("Unexpected remaining area")
    return sum(t * hookFinish(m, x) for x,t in acc.items())

def run_checks():
    n = 0
    for k in range(5,11):
        for b in range(2,5):
            c = coefficients(k-2,b)
            if c != powering(k-2,b):
                raise ValueError(("Recurrence", k, b))
            for q in range(1,(k-2)//2+1):
                if residual(k,q,b,c) != residual(k,k-2-q,b,c):
                    raise ValueError(("Symmetry", k, b, q))
                n += 1
    print("Recurrence and block-exchange cases", n, flush=True)
    for k,q,b in [(5,1,2), (5,1,3), (6,1,2), (6,2,2), (7,2,2)]:
        e = residual(k,q,b)
        low = tableau(k,q,b,False)
        high = tableau(k,q,b,True)
        if low != e or high != 2*e:
            raise ValueError((k,q,b,low,high,e))
        print("Matched full and residual LR degrees", k, q, b, e, flush=True)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--case", nargs=3, type=int, metavar=("k", "q", "B"))
    args = ap.parse_args()
    if args.check:
        run_checks()
    if args.case:
        size = residual(*args.case)
        print("Degree", 2*size)
        print("Predicted levels, inner first", [(size, 1), (2, 1)])
    if not (args.check or args.case):
        ap.print_help()
