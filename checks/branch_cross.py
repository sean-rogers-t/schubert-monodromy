"""Compare actual executable Lean output with inverse Pieri and adjunction.

Run from the built project root using lake env python -B checks/branch_cross.py.
The Lean fragment is an ordinary consumer of the proved evaluator. No generated
file, proof placeholder, external data or numerical tolerance is needed.
"""
import ast
from math import comb
from pathlib import Path
import subprocess

from branch_deletion import change, degree, parts


def projection(k, m, a, i):
    b = change(a, i, -1)
    d = degree(k, m, a)
    h = degree(k, m, b+(1,))
    # Independent signed canonical degree, including any lowered zero.
    can = (len(b) - k - m) * h + sum(
        (t-1) * degree(k, m, change(b, j, 1)) for j, t in enumerate(b)
    )
    assert can % 2 == 0
    return d, 1 + can//2, 2*d + can


def rank_two():
    # Cid-Muñoz and Pedreira, Another classification, Theorem 2.2.
    cases = 0
    for n in range(4, 33):
        m = n - 1
        for i in range(n//2+1):
            M = n-i
            b = (m-2,) + (2,)*i + (1,)*(n-2*i)
            h = comb(M, 2)+i-1
            assert h == degree(2, m, b+(1,))
            raised = [M-1] + [h+1-M]*i + [h+2-M]*(n-2*i)
            for j, value in enumerate(raised):
                assert degree(2, m, change(b, j, 1)) == value, (n, i, j)
            a = change(b, 0, 1)
            answer = (M-1, comb(M-2, 2), (M-1)*(M-2))
            assert projection(2, m, a, 0) == answer
            cases += 1
    print("Published plane-directrix family by inverse Pieri,", cases, "lists.", flush=True)


def compare():
    cases = []
    lists = 0
    for k in range(1, 5):
        for m in range(1, 6):
            if k*m > 9:
                continue
            for a in parts(k*m, m):
                lists += 1
                # Do not identify equal sizes. Check every position, including
                # first/last indices, in the given nonincreasing list.
                cases.extend((k, m, list(a), i) for i in range(len(a)))
    expected = [projection(k, m, tuple(a), i) for k, m, a, i in cases]
    script = """import Schubert.BEval
def examine (v : ℕ × ℕ × List ℕ × ℕ) : ℕ × ℤ × ℤ :=
  let (k, m, a, i) := v
  if h : i < a.length then
    Schubert.BEval.evaluate k m a.get ⟨i, h⟩
  else (0, -1, -1)
"""
    script += '#eval show IO Unit from do\n  for t in (' + repr(cases) + ' : List (ℕ × ℕ × List ℕ × ℕ)) do IO.println (reprStr (examine t))\n'
    result = subprocess.run(['lean', '--stdin'], input=script, encoding='utf-8',
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            cwd=Path(__file__).resolve().parents[1])
    if result.returncode:
        raise RuntimeError(result.stdout[-1900:])
    actual = [ast.literal_eval(line) for line in result.stdout.splitlines() if line.strip()]
    assert len(actual) == len(expected)
    for case, row, goal in zip(cases, actual, expected):
        assert row == goal, (case, row, goal)
    print("Lean and inverse Pieri agree for", lists, "multisets and all", len(cases),
          "moving positions, k<=4, m<=5, km<=9.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    rank_two()
    compare()
