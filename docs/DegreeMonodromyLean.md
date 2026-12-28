# How the degree controls recovery

Import [ExchangeDegreeMonodromy](../ThreeGlobal/ExchangeDegreeMonodromy.lean).
This adds a uniform theorem at fixed degree to the
[pointwise theorem without the degree](LocalMonodromyLean.md).
Throughout, constants are algebraically closed of characteristic zero
and all flag labels have independent generic parameters.

## Theorem

Fix a positive degree $d$. Among all ordinary Grassmannian Schubert
problems with this degree, when can **different permutation actions**
have the same supports of distance matrices on tuples of at most $L$
solutions? Keep repetitions in tuples and do not count occurrences.
A distance is $k-\dim(P\cap Q)$, or just its rank in the full ordered
list of attained distances.

For $L\ge2$ ambiguity is possible if and only if

$$
       d=AB, \qquad L\le A<B.
$$

For $L=0,1$ it is possible precisely for composite $d$.
Thus the least sufficient uniform arity `degreeLimit d` is

* zero when $d=1$ or $d$ is prime,
* two when $d$ is the square of a prime,
* otherwise one plus the largest divisor strictly below $\sqrt d$.

In particular the bound is at most $1+\lfloor\sqrt{d-1}\rfloor$.
The smallest degree admitting ambiguity at $L\ge2$ is $L(L+1)$.
The two consecutive factors achieve the bound.

[The geometric statement](../ThreeGlobal/ExchangeDegreeGeometry.lean)
uses both solution planes and the points of the determinantal
incidence. The notation `AtDegree` makes the two witnesses work over
**every** allowed field, with every label active. Its existential
quantifiers are for examples of ambiguity. The converse uniqueness
argument applies separately to any two ordered numberings, even from
different geometric problems or fields. See `unique_of_no_factor`,
`numeric_unique`, `sharp_examples` and `atDegree_iff_limit`.

## Why the factorization is necessary

For $L\ge3$ the support determines $(\min(N_i,Lj_i),j_i)$ in order.
Cancel equal initial levels. At the first disagreement the two alphabets
have sizes $M<N$ for one common width $j$ and $Lj\le M$.
Write the remaining degree in two ways
$$
     \binom Mj U=\binom Nj V.
$$
Then $U>V$. Equality of the truncated tails forces another differing
position in those tails. In particular $V\ge L$. The smaller
head degree $a=\binom Mj$ is at least $L$. If $a<U$ use $(a,U)$.
If $a\ge U$, use $(V,\binom Nj)$ since $V<U\le a<\binom Nj$.
Multiply the larger factor by the degree of the canceled prefix.
This proves the strictness even when $d$ is square.

At two positions only $\sum j_i$ is visible. If $d$ has no strict
nontrivial factorization, it is one, a prime or a prime square.
For $d=p^e$, [every tower](../ThreeGlobal/ExchangePrimeTower.lean)
consists of levels $(p^{a_i},1)$, where the positive exponents are
an ordered composition of $e$. Indeed the maximal power of $p$
dividing a binomial coefficient $\binom Nj$ is at most $N$
by Mathlib's `Nat.pow_factorization_choose_le`. But $\binom Nj>N$
for $2\le j\le N/2$. Conversely any such composition has the right
degree and is realizable. In degree $p^2$ the two lists have different
lengths, hence different pair data. One point and prime degrees give
a unique list even without observations. At composite degree a single
natural level and a pair of natural levels give the lower bound at
arity zero or one. This includes equal factors.

## Witnesses preserve all prescribed-row meet ranks

Let $2\le A<B$, $u=A-1$, $v=B-1$, $m=2(u+v)$. The eight partitions
$$
  (2u+v),(2u+v),(v,v,v),(v,v,v),(u),(u),(u),(u)
$$
and their version with $u,v$ interchanged give the lists
$[(A,1),(B,1)]$ and $[(B,1),(A,1)]$ on the same $4\times m$
rectangle. The two lists differ and the action classification is
unique up to permutation equivalence. Their truncated lists agree
through $A$. They first differ at $A+1$.

In both problems the numerical distances are twice the ordinals,
by the rank gap bound at height four. In general, numeric support
determines ordinal support since the ordered lists of attained
distances already agree at arity two. This proves sharpness in the
numeric interpretation too.

Here the agreement is stronger. In a tuple take *all* nonempty
subsets of positions. For each, record the dimension of the common
intersection $H$ of the corresponding planes and the four ranks
$\dim(H\cap F^i_{m+j-\lambda^i_j})$ for each flag. Align rows by
label $i$ and row number $j$, including rows padded by zero.
The following is the complete table, in one-based numbering.

| Dimension of $H$ | Flags 1 and 2 | Flags 3 through 8 |
|---|---|---|
| 0 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 2 | 1, 1, 1, 2 | 0, 0, 1, 2 |
| 4 | 1, 2, 3, 4 | 1, 2, 3, 4 |

For a pair meeting in dimension two let $p_i<q_i$ be its two jump
rows at the $i$th flag. Put $d_i=7-p_i-q_i$ in one-based indices,
$c_i=\lambda^i_{p_i}+\lambda^i_{q_i}$, $D=\sum d_i$ and $C=\sum c_i$.
The diagonal and mixed Euler inequalities in
[`two_jumps`](../ThreeGlobal/ExchangeTightEuler.lean) give
$D+2m\le C+4$ and $C\le2m$. In particular $D\le4$.
At each flag, checking the possible jump positions gives

$$
   2c_i+d_i\le(2u+v)d_i+e_i,
   \qquad (e_i)=(2,2,2v,2v,0,0,0,0).
$$

The sum of the right sides is at most
$4(2u+v)-3(4-D)+4+4v=4m+3D-8$ since $2u+v\ge3$.
The sum on the left is at least the same number. Equality holds at
every flag. [The equality cases](../ThreeGlobal/ExchangeTightEight.lean)
force precisely $(1,4)$ at the first two flags and $(3,4)$ elsewhere.

For larger collections fix a member $P$. A disjoint member forces
zero intersection. Otherwise every member either equals $P$ or meets
it in a two-plane containing both lines cut from $P$ by the first
steps prescribed on the first two flags. These two steps are disjoint
by genericity. The two lines therefore span a common two-plane,
which is the whole meet as soon as any member differs from $P$.
Consequently the full joint table on a tuple is determined by the
pair distances, and conversely one can read off the pairs. See
[`meetProfile_least`](../ThreeGlobal/ExchangeTightLeast.lean) and
[`table_iff`](../ThreeGlobal/ExchangeTightTables.lean).

The resulting comparison concerns the *supports* of simultaneous
tables. It does not compare multiplicities. The row labels are
aligned, but the absolute steps are different. For instance the
first flag uses step $v+1$ on one side and $u+1$ on the other.
No claim about arbitrary sums of several planes is implied.

## Executable recovery

[The decoder](../ThreeGlobal/ExchangeDegreeDecode.lean) avoids
searching for completions of a truncated list. For $L\ge3$ at the
sufficient threshold, every capped level has $j=1$. Indeed, for
$j=2$, divide the even member of $N,N-1$ by two. The resulting
two factors would give a forbidden factorization. For $j\ge3$
and $N\ge Lj$, the binomial coefficient exceeds $N^2$. Since $N$
divides $j\binom Nj$, it has a divisor $A$ dividing $\binom Nj$
with complementary part dividing $j$. Thus $N/j\le A\le N$ and
the complementary binomial factor exceeds $A$. Other tower degrees
can multiply the larger factor.

Read an uncapped size as is. At a capped head, if the tail is
uncapped, divide the remaining degree by its exact degree. Otherwise
both head and tail degrees are at least $L$ and must coincide.
Take an integer square root. Cancel the head degree and continue.
Any forbidden factorization of the tail would extend to one
of the original degree. The small arities use the prime-power cases.

`ThreePlane.Compute.LocalTests.byDegreeWindow` computes the degree
from the partitions by reference tests. It then uses the optimal
uniform arity for the second stage. The bound excludes the cost
of finding the degree in the first place.
A trial including raw degree searches on tiny inputs was interrupted
during high memory use. The [limit tests](../checks/PartitionLimit.lean)
separate the second stage and the full correctness proof.
[The meet consumer](../checks/PartitionMeets.lean) recasts the joint
table in explicit flag coordinates using nonempty subsets, including
the result at exactly a given tuple size.

## Dependencies and scope

```text
ordered classification + truncation -> observable view
binomial prime-power bound -> prime and prime-square exceptions
first alphabet difference + degree equality -> strict factors
strict factors + two natural levels -> sharp geometric witnesses
Euler inequalities + two prescribed lines -> all meets of a tuple
factor scan + division + square root -> executable decoder
degree tests + observer + decoder -> byDegreeWindow_eq
```

These are Lean deductions using the existing classification and
Mathlib. The uniform optimum can differ from the optimum for a
particular input. There is no claim of publication or priority.
