# The equation of a branch and two marked comparisons

## What this proves

The [recursive action theorem](RecursionLean.md) allows one letter permutation to act on several different fibers. To prove that these permutations can always be chosen independently, the [conditional induction](MixedRanks.md) needs invariants of marked solutions and control of their values when a pair of solutions collides. The results here concern that last issue. They apply to general ranks on the flag star. They are separate from the already unconditional [primitive theorem](Exchange.md).

Let $K$ be algebraically closed of characteristic zero. At a solution write $H$ for the arrow matrices on the subrepresentation and $Z$ for the induced matrices on the quotient. Let $b$ be the vector of ranks of the crossing from one solution to the quotient by another. At a divisorial collision of this type there is a prime equation
$$
                        J_b(H,Z)=0.
$$
Its ideal is the vanishing ideal of the incidence of pairs admitting an intertwiner of ranks $b$, by [Duo.rank_incidence](../ThreeGlobal/BranchIncidence.lean). The two blocks are individually independent at the collision. The graph and extension entries are free over them.

For a fixed equation, one candidate invariant is the coefficient vector of $J_b(H,-)$ up to scale. The other uses $J_b(-,Z)$. There are three different conclusions.

1. On a common ordinary graph chart, both coefficient vectors separate two solutions of displacement $b$.
2. In a complete nearest component, for a divisorial nearest swap, **one and the same side** has an absolutely irreducible equation after substitution and a regular marked field.
3. At a pair of critical packets, under the precise comparison hypotheses below, either of the field properties on the tested side gives polynomial identities on the entire specified pointed chart. The identities apply even when the coefficient vector vanishes. No choice of a nonvanishing denominator is required at either endpoint.

The third conclusion still retains the graph coordinates of the mark. Global invariance under changes of frame and the remaining hypotheses of [RankConstruction](../ThreeGlobal/ExchangeRankInduction.lean) are separate obligations.

## 1. A direct test for separation

For ordinary solutions $X,Y$ on a common chart, denote their blocks by $H_X,Z_X,H_Y,Z_Y$. The composite $X\hookrightarrow V\to V/Y$ intertwines $H_X$ and $Z_Y$ and has rank vector $b$ when the displacement is $b$. Thus
$$
           J_b(H_X,Z_Y)=0,\qquad
           J_b(H_X,Z_X)J_b(H_Y,Z_Y)\ne0.
$$
Both nonvanishings follow from independence of the ordinary diagonal blocks. Evaluate the two restriction polynomials at $Z_Y$, or the two quotient polynomials at $H_X$. In each comparison one vanishes and the other does not. This proves nonassociation in both orientations. [PacketChart.separate_crossing](../ThreeGlobal/ExchangeOrientationSeparation.lean) works with any nonzero polynomial in the incidence ideal for this displacement. It does not compare two different displacements.

## 2. Why the crossed tuple gives an absolute equation

Write $x$ for the tested block and $y$ for the opposite block taken from the other sheet, in the algebraically closed ordinary overfield $L$. The order matters.

| Tested entries $x$ | Opposite entries $y$ | Pair in the original equation | Mark on the tested side |
|---|---|---|---|
| $H_X$ | $Z_Y$ | $(H_X,Z_Y)$ | $X\cap Y$ in $X$ |
| $Z_X$ | $H_Y$ | $(H_Y,Z_X)$ | $(X+Y)/X$ in $V/X$ |

At a divisorial swap the **whole** ideal of relations on the crossed tuple in either row is $(J_b)$. This follows by taking the diagonal entries in the mixed chart identity of [collision_critical](../ThreeGlobal/BranchArrowResidue.lean). The projection of the ideals is verified by renaming the polynomial variables in [mixed_ideal](../ThreeGlobal/ExchangeOrientationAbsolute.lean). Without this ideal equality, the crossing argument in §1 would prove only vanishing.

Put $F=K(x)$. The specialized equation $P$ generates the kernel of $F[Y]\to L$ evaluating at $y$. Clear all denominators in a relation, apply the original ideal identity, and cancel the nonzero common scalar. This is [relative_ideal](../ThreeGlobal/ExchangeOrientationMixed.lean). A variable of the opposite block occurs in $J_b$. Its partial derivative has strictly smaller degree in that variable and is nonzero in characteristic zero. Its value at the crossed tuple is nonzero, since otherwise $J_b$ would divide it. Consequently $P$ is irreducible over $F$ and has a smooth zero at $y$.

The [ordered-pair argument](../ThreeGlobal/ExchangeOrientation.lean) gives a choice of row on which each automorphism of $L$ over $F$ agrees on all scalars algebraic over $F$ with an automorphism fixing the ordinary ordered pair and the arrows. The latter fixes both $x$ and $y$. Here is the [factor argument](../ThreeGlobal/ExchangeOrientationField.lean) in Lean.

* Choose a prime factor $Q$ of $P$ in $L[Y]$ vanishing at $y$ and normalize a nonzero coefficient of $Q$ to one. Unique factorization gives only finitely many such normalized divisors. Hence every coefficient of $Q$ has finite orbit over $F$ and is algebraic over $F$.
* Write $P=QR$. Smoothness gives $R(y)\ne0$. For every lift $\tau$ fixing $x,y$, primality implies $Q\mid\tau Q$, since $Q$ cannot divide $\tau R$. Apply the inverse lift and use the normalized coefficient to conclude $\tau Q=Q$.
* Thus all automorphisms fixing $x$ fix $Q$. Their fixed field is $F$ in this characteristic. Cancellation gives the same descent for $R$, so $R$ is a unit by irreducibility over $F$.

This proof permits $y$ to have transcendental coordinates. The smoothness hypothesis is essential to this reasoning. For example $Y_1^2-sY_2^2$ over $K(s)$ splits geometrically even though every lift fixes the origin. At the origin the gradient is zero.

[Duo.absolute_side](../ThreeGlobal/ExchangeOrientationAbsolute.lean) returns the ordered-pair lifting property, regularity of the indicated cut and primality over $L$ in the **same disjunct**. Only one application of the orientation theorem is needed.

## 3. Passing to a second marked field

For the rank equation of a swap of displacement $v$, a shorter comparison can have a different displacement $d$. Write $b$ for the nearest displacement. There are two uses of the field argument.

* When $v=b$, the nearest equation is prime over the entire closed ordinary field on the chosen side. [transfer_prime](../ThreeGlobal/ExchangeOrientationTransfer.lean) transports this conclusion to another tested tuple with the same ideal over $K$. Embed both fields in a common closed overfield, align the tuples by an automorphism, and use preservation of irreducibility under extension of an algebraically closed field. The last assertion follows from descent of normalized factors. Irreducibility reflects to the smaller field because mapping coefficients reflects units.
* When $d=b$, one uses the regular **pointed** field for the nearest cut. In an ordinary pair the two pointed coordinate charts are jointly free by [marked_pair](../ThreeGlobal/ExchangeOrientationSeparation.lean). [CutRegular.regular_over](../ThreeGlobal/ExchangeOrientationRegular.lean) transports the absence of new algebraic scalars to a second free tuple in the same pointed chart with independent unmarked block. Align the full tuples in a common overfield. They give equal images of the two coordinate fields. Adjoining one more scalar to the independent unmarked tuple detects transcendence over that tuple. This transfers algebraicity and hence scalar descent. The [regular extension lemma](../ThreeGlobal/ExchangeOrientationField.lean) then preserves irreducibility of the other rank equation.

The second argument requires compatible pointed charts. Equality of the unmarked ideals alone would not identify those fields. Neither argument asserts the corresponding claim when both $d$ and $v$ differ from $b$.

## 4. Exactly what the derivative calculation implies

Let $X$ be the first critical packet and $P$ the other critical packet at a tuple of arrow entries of height one. Assume the first is a balanced fold with the displayed rank divisor, the two packets have the same prescribed dimensions, and
$$
          \langle\dim(P\cap X),\dim V-\dim(P+X)\rangle=0.
$$
The last equality follows for a comparison preserving the ordinary sum dimensions by [exterior_euler_of_flat](../ThreeGlobal/ExchangeOrientationMarked.lean). Here $\langle-,-\rangle$ is the Euler pairing of the inward directed star. Choose graph charts for $P\cap X$ in $X$ and $(P+X)/X$ in $V/X$.

The [marked_data theorem](../ThreeGlobal/ExchangeOrientationMarked.lean) recovers the single incidence parameters from the two charts, a lift and the remaining free entries. The Euler equality gives the required count of parameters. The combined tuple has defect at most one. A dependence on a single chart would leave the other free over it, contradicting the mixed equation. Each chart is therefore separately free. If $a$ denotes one of the chart tuples and $y$ the opposite unmarked block, the kernel of evaluation on $y$ over $K(a)$ has height at most one. For the latter bound take a largest independent selection from the remaining parameters over $K(a,y)$. This selection together with $y$ is independent over $K$ and recoverable from those remaining parameters. Counting it and using the tower formula gives the bound. Joint freedom of the special charts is never assumed.

Choose the tested side and let $M(a)$ be its unmarked block. Write the tested polynomial with the opposite variables $Y$ left formal as
$$
                       P(a,Y)=\sum_\nu c_\nu(a)Y^\nu.
$$
Primality over the closed field or the regular marked field alternative in §3, together with the height bound, shows that the relative kernel at $y$ is exactly $(P(a,Y))$ over $K(a)$. The kernel is nonzero and principal. The irreducible polynomial in it generates it.

For the restriction test hold fixed the graph and the subobject arrows. For the quotient test hold fixed the graph and the quotient arrows. [The chart velocities](../ThreeGlobal/ExchangeOrientationVelocity.lean) annihilate the marked source or land in the marked target, respectively, by differentiating the inclusion or projection identity. The [gradient theorem](../ThreeGlobal/BranchGradient.lean) and [polynomial chain rule](../ThreeGlobal/ExchangeOrientationChain.lean) give
$$
                     \sum_\nu (\partial_i c_\nu)(a)y^\nu=0
$$
for each discarded slot $i$. Only the coefficients have been differentiated. Differentiating the dependent point $y$ here would introduce an unwanted term.

Thus $P(a,Y)$ divides its coefficient derivative, which has no larger $Y$-degree. Proportionality and freeness of $a$ give the polynomial identities
$$
                (\partial_i c_\nu)c_\mu=(\partial_i c_\mu)c_\nu.
$$
For $c_\mu\ne0$ remove a common factor, writing $c_\nu=wu$ and $c_\mu=wv$ with $u,v$ coprime. Each of $u,v$ divides its own partial. In characteristic zero a variable occurring in either polynomial would give a nonzero partial of strictly smaller degree. [Thus both omit the discarded slots](../ThreeGlobal/ExchangeOrientationRatios.lean).

For arbitrary points $s,t$ agreeing on the retained coordinates, cross multiplication now gives
$$
                    c_\nu(s)c_\mu(t)=c_\nu(t)c_\mu(s).
$$
The equality also holds if $c_\mu$ is identically zero. No division takes place at $s$ or $t$. These conclusions are [projective_inside and projective_outside](../ThreeGlobal/ExchangeOrientationObservation.lean), using [universal_cross](../ThreeGlobal/ExchangeOrientationProjective.lean). They quantify over every extension field in the stated universe. At a zero vector this is an identity of minors, without a claim that the point defines a projective line.

## 5. What changes are actually allowed?

Let $M$ be an arrow family and $A$ a subrepresentation. A perturbation $W$ of all its arrows passes the first test if $W_e$ kills $A_s$ for every arrow $e:s\to t$. It passes the second if $W_e$ has image in $A_t$ for every such arrow. Either hypothesis makes $A$ a subrepresentation of $M+W$.

The [finite perturbation argument](../ThreeGlobal/ExchangeOrientationWindow.lean) uses the same graph of $A$ for both families. Write $\iota$ for the graph inclusion and $\pi$ for projection to the quotient. In the first test, $W_e\iota_s=0$. The two identities for $M_e\iota_s$ and $(M_e+W_e)\iota_s$ have the same left side. Multiply by the retraction of $\iota_t$ to see that the restricted arrows coincide. In the second test, $\pi_tW_e=0$. Multiply the two identities on the right by a section of $\pi_s$ to see that the quotient arrows coincide.

In each case all retained coordinates agree. Thus `Agrees` for that chart implies vanishing of every coefficient minor for $M$ and $M+W$. This is the content of `Agrees.perturb`. The variant `perturb_all` assumes the chart identities for every constant chart of the stated rank over an infinite base and chooses one covering $A$. For an application of §4 it would suffice to exhibit one common chart for the collision mark and the desired mark. Showing this compatibility in the whole construction remains a separate step.

## 6. Boundary of the proof

The [remaining construction](MixedRanks.md#5-the-precise-remaining-implication) must still give intrinsic colors in all frames, the weight and observation data, specialization of equal colors, and the comparison rules for inertia. In particular the proofs of chart identities above have explicit hypotheses about the fold, equations, dimensions and supplied marks. The assembly of these data for all required pairs and the removal of graph and frame choices are part of the unfinished proof. The general forward implication in [Full](Full.md) is still a written argument for review.

The arguments in this note are project deductions. Separate internal readings checked the two orders of the crossed tuple, the factor descent, both height estimates, the transfer between fields, the two velocity identities and the distinction between minors and defined projective points. See the [checked signatures](../three-global-evidence/statements.txt) and [independent consumer and dependency scan](../three-global-evidence/explicit.txt).
