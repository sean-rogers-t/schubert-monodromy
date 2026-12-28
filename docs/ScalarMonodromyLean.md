# Computing Schubert monodromy from two frames

The [partition theorem](PartitionAlgorithmLean.md) gives a total reference
classifier. A threshold test for $c$ distinct pairs can introduce $2cnk$
frame entries. In the algorithm below, **one pair of canonical frames
suffices for each distance**, regardless of the unknown degree.
Here $n=k+m$.

~~~lean
import ThreeGlobal.ExchangeRootSets
open ThreePlane.Compute
#check Scalar.byRootSets
#check Scalar.byRootSets_eq
#check Scalar.rootBin_eq
#check Scalar.rootDegree_eq
#check Scalar.cardinality_some
#check Scalar.cardinality_none
~~~

For all natural $k,m$ and all raw lists of lists of natural numbers,
`Scalar.byRootSets k m l = classify k m l`.
It gives the validation failure, zero solutions, or the exact degree
and the ordered list of subset actions from the innermost level out.
The [standalone consumer](../checks/PartitionRootSets.lean) specializes
the same flag-coordinate specification as for the reference method.
The incidence comparison follows from equality of the returned data
and the [incidence consumer](../checks/PartitionConsumer.lean).
The geometric interpretation uses algebraically closed constants of
characteristic zero and independent generic complete flags.
The generic arithmetic action over any characteristic-zero constants
agrees by the project's [arithmetic comparison](ArithmeticLean.md).

## A general point counter

Let $p$ be a quantifier-free Boolean combination of integer polynomial
equations and inequations in $s$ unknowns and parameters indexed by $T$.
The type of unknowns has a finite effective enumeration. The parameters
have decidable equality. Interpret them at any family algebraically
independent over $\mathbb Z$ in an algebraically closed field $E$ of
characteristic zero. No numeric parameter values are needed at runtime.

[Scalar.cardinality](../ThreeGlobal/ExchangeCardinality.lean) returns

* `some c` exactly when the solution set in $E^s$ is finite with $c$
  distinct points, including `some 0` for an empty locus,
* `none` exactly when that solution set is infinite.

This counts geometric points. A nonreduced point contributes one.
It also applies with no parameters and with no unknowns. In the latter
case there is just one possible empty tuple. Neither the proof of
finiteness nor a bound on the number of points is a runtime input.

### One fresh parameter separates all old points

Pass to an algebraically closed field $L$ containing $E$ and an element
$u$ transcendental over **all of $E$**. The parameters together with
$u$ are still algebraically independent. Choose an effective ordering
of the coordinates and form the scalar
$$
  z(y)=\sum_{i=0}^{s-1} y_i u^i .
$$
For distinct $E$-tuples the difference of the two polynomials is
nonzero, hence their values at $u$ are distinct. This argument only
gives injectivity on the original tuples. On arbitrary $L$-tuples
it would fail as soon as $s>1$.

If the old solution set $S$ is infinite, the new scalar image contains
an infinite set. If $S$ is finite, there are **no additional solutions**
in $L$. To see this, name the coordinates of the old points as
parameters and conjoin the conditions excluding all of them. An
$L$-point outside $S$ would make the new existential formula true over
$L$. The [elimination theorem](../ThreeGlobal/ExchangeEliminateProject.lean)
reduces it to a quantifier-free condition on the named parameters.
The embedding $E\to L$ reflects this condition, giving a contradiction.
This part of the argument works with arbitrary named parameters,
independently of their algebraic relations.

See [finite base change](../ThreeGlobal/ExchangeScalarBase.lean),
[separation](../ThreeGlobal/ExchangeSeparateGeneric.lean) and
[the two cases](../ThreeGlobal/ExchangeScalarSize.lean). The proof
uses an extension field and the old finite set. The program simply
adjoins one parameter symbol, constructs the
[graph of the scalar](../ThreeGlobal/ExchangeScalar.lean) and
eliminates the original unknowns, leaving a formula in $z$.
Its coefficients are rational functions in the old parameters and $u$.

### Counting a Boolean formula in one variable

Over an infinite algebraically closed field every such unary set is
finite or cofinite. Store a signed polynomial, meaning either its roots
or their complement. Normalize zero and nonzero constant atoms to
the full or empty set. Every stored root set must have
nonzero defining polynomial. The [Boolean operations](../ThreeGlobal/ExchangeCut.lean)
use products for unions of root sets, a division-free common divisor
for intersections and a sign change for complements.

There is a useful formula for set difference. For $p\ne0$ put
$$
  r = p/\gcd(p,p'q).
$$
Here the quotient is defined up to an overall nonzero scalar.
At a root of $p$ of multiplicity $a$, $p'$ has multiplicity $a-1$.
The divisor therefore removes all $a$ copies if $q$ vanishes there
and exactly $a-1$ otherwise. Consequently $r$ has simple roots and
its zero set is $V(p)\setminus V(q)$. The formula includes $q=0$.
The [quotient algorithm](../ThreeGlobal/ExchangeRootDiffQuotient.lean)
clears leading coefficients as it divides, and
[the multiplicity proof](../ThreeGlobal/ExchangeRootDiff.lean) works
over extension fields. Characteristic zero is essential here.

For a nonzero equation $p$ the
[distinct root count](../ThreeGlobal/ExchangeDistinct.lean) is
$\deg p-\deg\gcd(p,p')$. A cofinite output has infinitely many points.
This is why a single number with a default of zero would be inadequate
as a general output type.

## Counting solutions and ordered pairs

Counting all frames would give infinitely many witnesses on any
positive-dimensional plane. Even normalizing a pivot block to the
identity leaves overlapping charts. Instead scan a fixed enumeration
of row selections. Require the first invertible block to equal the
identity and every earlier block to be singular.

The vanishing of a row minor is independent of basis. The first
invertible block therefore depends only on the plane. Multiplying
on the right by the inverse of this block gives existence. Two
frames in this normalization representing the same plane are equal.
The [canonical frame proof](../ThreeGlobal/ExchangeCanonicalPairFrames.lean)
includes $k=0$, using the empty minor.

The [pair model](../ThreeGlobal/ExchangeCanonicalPair.lean) uses two
such frames $A,B$, the ordinary incidence conditions for **the same**
generic flags, and $\operatorname{rank}[A\mid B]=k+b$.
It is in bijection with ordered solution pairs at distance $b$.
Because the solution set is finite, every call to
`Scalar.rootBin` on a valid input returns a finite count.
The default value in the [wrapper](../ThreeGlobal/ExchangeRootSets.lean)
is thus unreachable. The diagonal count is the degree. For a positive
degree, divide the positive off-diagonal counts by the degree in
increasing distance order. [Ordered recovery](RecoveryLean.md)
computes the action. A separate single-frame version computes
the ordinary degree with only $nk$ frame entries.

## Independent approaches and limitations

For a second separation proof, suppose $B$ bounds the size of a
finite locus. For each pair of distinct old tuples, at most $s-1$
integer slopes cause a collision, by the univariate root bound.
Use truncated subtraction when $s=0$. Among the first
$1+\binom B2\max(s-1,0)$ slopes at least one is injective.
Take the maximum of the projected counts.
[Scalar.byProjection](../ThreeGlobal/ExchangeScalarPairs.lean)
obtains $B$ from coordinate elimination. This argument stays over
the old field. [Scalar.byScalar](../ThreeGlobal/ExchangeScalarOnce.lean)
uses a single transcendental slope. Both earlier algorithms count a
**finite** unary image by restricting to zeros of the nonzero atoms,
then applying a [recursive sieve](../ThreeGlobal/ExchangeSieve.lean).
Both agree with the reference on all raw inputs.

Two failures explain the signed implementation. The earlier finite
sieve can report zero on the whole affine line, which has no nonzero
atom to supply candidates. Its inclusion-exclusion strategy can also
expand exponentially. Signed polynomials avoid this recursive
expansion and detect infinity. They can still have enormous arithmetic
cost. A union of $h$ copies of $V(z-1)$ formed by multiplying
uncollected lists can have $2^h$ terms although the answer is one.
Earlier stress runs on overlapping equations were interrupted.
The bounded number of frame variables gives no practical time bound
on Boolean elimination, determinants or polynomial arithmetic.

## Dependencies

~~~text
frame normalization + incidence ranks  →  single and pair bijections
elimination + finite base change       →  one separating scalar
univariate gcd + exact division        →  signed root sets
scalar + signed root sets              →  cardinality, including infinity
bijections + cardinality               →  degree and ordered counts
counts + recovery + classification     →  byRootSets_eq, both actions
~~~

These are project deductions, with Mathlib providing the algebraic
foundations. The [comparisons](../checks/PartitionScalar.lean) and
[raw-input consumer](../checks/PartitionRootSets.lean) verify the
interfaces independently. This work does not prove correctness of
the separate Python Littlewood–Richardson implementation or claim
external validation or priority.

The [polynomial construction](SchubertEquationLean.md) also gives
a compressed solver using minimal equations for finite root sets and
a separating integer over the original flag field. See the
[reproduction instructions](PartitionChecks.md).
