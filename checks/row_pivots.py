"""Test actual row permutations and local maximal minors by enumeration."""
from itertools import product, permutations, combinations


def graph_charts(q):
    """Use all pairs of vectors to produce every two-plane over F_q."""
    vectors = list(product(range(q), repeat=4))
    planes = {frozenset(tuple((a*r+b*s) % q for r, s in zip(x, y))
                        for a, b in product(range(q), repeat=2))
              for x, y in combinations(vectors, 2)}
    planes = {H for H in planes if len(H) == q*q}
    assert len(planes) == (q*q+q+1)*(q*q+1)
    charts = failed = 0
    for H in planes:
        good = 0
        for p in permutations(range(4)):
            P = {tuple(v[j] for j in p) for v in H}
            X = {w[:2]: w[2:] for w in P}
            if len(X) != q*q:
                continue
            good += 1
            graph = {(a, b) + tuple((a*r+b*s) % q for r, s in zip(X[1, 0], X[0, 1]))
                     for a, b in product(range(q), repeat=2)}
            assert graph == P
            if graph != {tuple(v[p.index(j)] for j in range(4)) for v in H}:
                failed += 1
        assert good
        charts += good
    assert failed
    print(f"F_{q}: {len(planes)} two-planes, {charts} graph charts, "
          f"{failed} detect permutation reversal.")


def mul(a, b):
    """F4 = F2[t]/(t^2+t+1), elements 0,1,t,1+t coded as 0,1,2,3."""
    if not a or not b:
        return 0
    return (1, 2, 3)[(a+b-2) % 3]


def local_frames():
    """Reduce Z/4 to a field strictly larger than its residue field."""
    good = ok = rejected = 0
    for u, v in product(product(range(4), repeat=3), repeat=2):
        image = {tuple(a % 2 for a in w) for w in (u, v)}
        if len(image) != 2 or (0, 0, 0) in image:
            continue
        assert len({tuple(mul(x, a % 2) ^ mul(y, b % 2) for a, b in zip(u, v))
                    for x, y in product(range(4), repeat=2)}) == 16
        span = {tuple((x*a+y*b) % 4 for a, b in zip(u, v))
                for x, y in product(range(4), repeat=2)}
        assert len(span) == 16
        good += 1
        seen = False
        for i, j in combinations(range(3), 2):
            det = (u[i]*v[j]-u[j]*v[i]) % 4
            projected = {(w[i], w[j]): w[3-i-j] for w in span}
            if not det % 2:
                rejected += det == 2
                assert len(projected) < 16
                continue
            seen = True
            assert len(projected) == 16
            assert all(z == (a*projected[1, 0]+b*projected[0, 1]) % 4
                       for (a, b), z in projected.items())
            ok += 1
        assert seen
    assert (good, ok, rejected) == (2688, 4608, 1728)
    print(f"Z/4 to F_4: {good} full-rank frames, {ok} unit minors, "
          f"{rejected} determinant-2 choices rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    for q in (2, 3):
        graph_charts(q)
    local_frames()

