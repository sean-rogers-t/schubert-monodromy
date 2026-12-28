# A polynomial for Schubert monodromy

## The result

Let $k,m$ give a Grassmannian rectangle, $n=k+m$, and let $l$ be a
valid labeled list of partitions of total area $km$. The flags are
independent and generic. Write $F=K(T)$ for the function field of the
open flag cell, with $T$ the entries below the diagonal in one lower
unitriangular matrix per label. The constant field $K$ has characteristic
zero. Let $E=\overline{F}$ and let $d$ be the number of solutions in $E$.

There is a **single executable construction from the partitions**
of a polynomial code whose coefficients are rational functions in the
original $T$. For every such $K$, interpreting the same code in $F[Z]$
gives a nonzero polynomial $P$ with the following properties.

1. Its degree is $d$. There are exactly $d$ distinct roots in $E$.
   For $d=0$ this gives a nonzero constant.
2. For $d>0$ it is irreducible over $F$.
3. There is a bijection $e$ from generic solution planes to these roots
   such that, for each $\sigma\in\operatorname{Aut}(E/F)$,
   $$
       \sigma(e(H))=e(H')\quad\Longleftrightarrow\quad \sigma H=H'.
   $$
   The permutation image on the roots is also the action on lifts to the
   actual closed determinantal incidence. In particular its ordered
   subset tower is the one produced by the [partition algorithm](PartitionAlgorithmLean.md).

This realizes the permutation action over the flag field. It does not
compute a specialization over the rationals with the same Galois group.
The construction treats the geometric case by taking $K$ algebraically
closed. The result for other characteristic-zero constants concerns
the generic arithmetic action.

~~~lean
import ThreeGlobal.ExchangeResolventAction
open ThreePlane.Compute
#check Resolvent.fromPartitions
#check Resolvent.overFlags_spec
#check Resolvent.code_size
#check Resolvent.geometric
#check Resolvent.incidence
#check Resolvent.irreducible
#check Resolvent.positive
~~~

The raw function returns `Except InputError` with a sparse polynomial on
success. Its coefficient lists are executable data. Interpretation as a
polynomial over an abstract field, the bijections and the proof of the
action are mathematical constructions used only in the correctness proof.
[The external interface within the project](../checks/PartitionPolynomial.lean)
states the result directly using the matrices and absolute automorphisms
of the independent flag-coordinate specification.

## Separating the points over the original field

Use the [canonical frame model](ScalarMonodromyLean.md). A solution
plane has exactly one frame whose first invertible row block is the
identity. List the $s=nk$ entries of a frame in the implementation's
fixed order, as $y_0,\ldots,y_{s-1}$. The previous algorithm first
gives the geometric degree $d$, using a new transcendental parameter.
The new parameter is discarded at this stage.

For $t$ a nonnegative integer put
$$
           h_t(y)=\sum_{i=0}^{s-1}t^i y_i.
$$
For two distinct frames their scalar difference is a nonzero polynomial
in $t$ of degree at most $s-1$. Thus a separating integer exists in
$$
   0\le t\le \binom{d}{2}\max(s-1,0).
$$
This also works for the empty locus or empty tuple of coordinates.
For every trial the algorithm eliminates the frame entries from
$Z=h_t(y)$ and the frame incidence formula. It constructs an equation
whose roots are **exactly** the attained scalar values, with degree
equal to their number. The first trial of degree $d$ is therefore a
bijection on the finite locus. The [search and bound](../ThreeGlobal/ExchangeResolvent.lean)
are proved for any finite constructible set in the input language.
[Interpretation](../ThreeGlobal/ExchangeResolventField.lean) maps
the coefficient field into $K(T)$ and preserves that degree.

The search is necessary for this argument. A particular linear
functional can identify two points, and a general equation vanishing
on the scalar image can have extra factors or multiplicities. In either
case comparing degrees alone could give an incorrect acceptance test.

## Keeping the unary equations small

The [general counter](ScalarMonodromyLean.md) uses signed polynomials
to represent finite sets or their complements. A signed root set is
still valid with arbitrary multiplicities. Here the returned equation
has to have minimum degree. We add the following refinements.

* [Compression](../ThreeGlobal/ExchangeNormalUni.lean) collects
  permutation-equivalent monomials, drops zeros and combines rational
  coefficients with equal denominators. It preserves the polynomial.
  A degree-$D$ univariate output has at most $D+1$ terms.
* [Cancellation and exact division](../ThreeGlobal/ExchangeCompactUni.lean)
  allow any polynomial-preserving simplification after each step.
  The gcd and quotient algorithms even preserve the overall scalar
  of their reference counterparts.
* [Boolean operations](../ThreeGlobal/ExchangeCompactCut.lean)
  keep the degree equal to the number of distinct points on the
  finite side. To remove repeated roots of $p\ne0$, use the earlier
  difference formula with $q=1$. To take $V(p)\setminus V(q)$, use
  $p/\gcd(p,p'q)$ directly. Before multiplying for a union, test for
  proportionality and for containment in either direction.
  A constant difference polynomial certifies the corresponding
  containment. No roots have to be computed for this test.
* [Minimality](../ThreeGlobal/ExchangeCompactRoots.lean) follows
  from the root bound. Any nonzero polynomial containing the same
  finite locus has degree at least as large. The empty locus uses $1$.

These refinements address two concrete failures. Unions of identical
linear factors made the uncollected code grow exponentially. Simply
removing multiplicities and identifying proportional polynomials still
allowed large scalar factors when repeatedly adjoining a *proper*
subset. For instance $V(Z-1)\subset V(Z(Z-1))$. Testing containment
preserves the larger set's existing equation.

The $d+1$ bound concerns the number of coefficients in the final
polynomial. It gives no comparable bound on the sizes of their
numerators and denominators, intermediate equations or running time.
Eliminating a large determinantal formula may still be impractical.
[Scalar.byCompact](../ThreeGlobal/ExchangeCompactSolver.lean) uses
the same refinements for point counts and returns the reference
classification on all raw inputs.

## Why the polynomial has the right group

The normalized frame equations are defined over $F$. Applying a
field automorphism fixing $F$ preserves those equations. Taking
column spaces intertwines entrywise conjugation with the actual
action on planes. The integer slope is fixed too. The resulting
bijection from planes to roots is equivariant for **each** field
automorphism. In particular the subgroup acting trivially is the
same on both sides. See the [frame action](../ThreeGlobal/ExchangeFrameMotion.lean)
and the [Schubert equation](../ThreeGlobal/ExchangeSchubertEquation.lean).

For positive degree the action on planes is transitive by
[global_transitive_all](../ThreeGlobal/Free.lean). In a factorization
$P=AB$ over $F$, one factor contains a root. It contains the entire
orbit, hence at least $d$ distinct roots. It has degree at least $d$,
forcing the other factor to be a unit.
[This argument](../ThreeGlobal/ExchangeRootIrreducible.lean) needs
no algebraic-closure hypothesis on the extension once the full root
count and transitivity have been proved.
[The final transfer](../ThreeGlobal/ExchangeResolventAction.lean)
identifies the tower in both directions.

~~~text
canonical frame bijection → equivariant frame action ─────────────────┐
point count + integer separation → injective trial                    │
gcd + compression → minimum-degree equation → exact bijection ────────┤
                                                      root action ←──┘
transitivity + full root count → irreducibility
root action + incidence comparison + classification → ordered tower
~~~

All assertions above about the generic action are deductions in this
project using the existing classification, transitivity and Mathlib
field and polynomial theory. The separation idea and transitivity
argument are elementary. No priority claim is made.
