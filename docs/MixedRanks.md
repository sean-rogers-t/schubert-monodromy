# From mixed ranks to independent permutations

**Conclusion.** The [unrestricted classification](ClassificationLean.md) holds in Lean. The [rank construction](../ThreeGlobal/ExchangeRankConstruction.lean) discharges the last hypothesis of `schubert_full_of_rank`. The formal proof uses the [recursive restriction](RecursionLean.md), [marked comparisons](MarkedPrime.md) and [two geometric tests](RankTests.md). The [inverse theorem](RealizationLean.md) is independent.

The Lean geometry uses complete flag arms, with the ambient dimensions fixed by $n$. The inductive problems on these same arrows allow arbitrary balanced subdimensions. The result here makes no assertion about arbitrary ambient star dimensions or orientations.

## 1. Proof dependencies

~~~text
ordinary generic flags → balanced packets, same permutation images
  ├─ canonical transformation at nearest displacement
  │    ├─ noncomplete → adjacent subset size → strictly smaller degree
  │    └─ complete → component problem → strictly smaller degree
  │          ├─ vertical inertia → exact synchronized layer
  │          ├─ mixed comparison → compatible signs on both ranks
  │          └─ quotient presentation → actual nearest edges in coordinates
  ├─ collision → intrinsic mixed prime and its derivative
  ├─ nearest pair → one regular orientation and an absolute equation
  ├─ two marked charts → height bounds → coefficient identities
  └─ frame covariance and coefficient invariant and specialization → RankConstruction
           ↓
     joint support obstruction → rank separation and no mutual descent
           ↓
     exclusion of internal moves and complementary synchronization
           ↓
     independent layer → full action on both Schubert fibers
~~~

The [final assembly](ClassificationLean.md) uses the same orientation and the same generic family for both tests in any comparison.

## 2. Mixed ranks and simultaneous signs

Let $H,T$ be two moving packets, possibly of different ranks, at a common divisorial specialization. Compare the sum vectors for the two possible orientations of their swaps. If the vectors are different, at least one orientation preserves the rank of the sum at **every vertex simultaneously**. This is [Problem.mixed_flat](../ThreeGlobal/BranchBendFlat.lean). No assertion of flatness for both choices, or for equal sum vectors, is needed.

Here is the linear algebra behind the proof. Write $P,Q$ for integral projectors onto $H,T$. For $M=(1-Q)P$ choose matrices $A,B$ so that $AMB=1$ of size the rank of the residue of $M$, using a unit minor. Rank zero is allowed. At each vertex put
$$
 C=PBA(1-Q),\quad D=(1-Q)(1-C),\quad S=1-DP,\quad
 Y=S^{-1}-1 .
$$
Then $DP=M-MBAM$ reduces to zero, so $S$ is invertible. The corrected subspace $H'=SH$ satisfies $H'+T=\ker D$. The latter has constant rank as it is the kernel of a projector. For every arrow $m:s\to t$ use
$$
 m'=m+(1-D_t-C_t)mY_s-D_t m(1-D_s).
$$
The new arrow preserves $H'$ and $T$ and has the original reduction. On $H'\cap T$, the class of $Y$ modulo $H'+T$ intertwines the corrected arrows. This intertwiner has exactly the vector of lost ranks. Indeed $Y(Su-Cu)=Du$ for $u\in H$, with $Su-Cu\in H'\cap T$, so
$$
 (H'+T)+Y(H'\cap T)=H+T.
$$
This proof avoids assuming a single order of vanishing for all the lost directions. See [the splitting](../ThreeGlobal/BranchBendSplit.lean), [arrow correction](../ThreeGlobal/BranchBendArrow.lean) and [rank computation](../ThreeGlobal/BranchBendRank.lean).

If some rank is lost, the corrected arrow tuple cannot be independent. Generic mixed Hom vanishing would contradict the nonzero intertwiner. Its prime of relations must therefore equal the height-one prime of the common reduction. The [transport lemma](../ThreeGlobal/BranchMixTransport.lean) uses algebraicity of the two marked charts to transport the corrected pair simultaneously, preserving the full vector of lost ranks. One cannot simply embed generic arrows into their dependent residue. At the special pair, the [space of relative intertwiners](../ThreeGlobal/BranchMixLine.lean) has dimension at most one. Two nonflat choices would give proportional nonzero elements and hence identical loss vectors, contrary to the different generic sums.

[Problem.complete_generators](../ThreeGlobal/BranchBendQuotient.lean) combines that result with the orientation of all [inertia swaps](BranchLean.md). For the chosen component map $f$, the sum rank minus the intersection rank of $X,f(X)$ is the nearest displacement $b$. If the component moves, the opposite representative gives a strictly worse comparison at the center, by the triangle inequality and the definition of different components. The simultaneous sign comparison therefore links the two levels. [Problem.present](../ThreeGlobal/ExchangePresent.lean) recovers a presentation of the smaller full action with single exchanges at the actual nearest distance. An arbitrary isomorphism to an abstract group would not suffice.

## 3. Where the two rank tests should come from

At a divisorial collision of two sheets, denote the restriction and quotient at the common limit by $H,Z$, with dimensions $h,z$. Write $b$ for the displacement vector of the generic pair. In [Duo.tangent_rank](../ThreeGlobal/BranchRankTangent.lean), every nonzero relative tangent has vertex ranks $b$ after projection to the normal blocks. The proof transports the exact graph difference via the mixed parameter tuple and uses proportionality on the tangent line. A first derivative of an arbitrary matrix curve need not have the rank of its generic difference.

[Duo.rank_incidence](../ThreeGlobal/BranchIncidence.lean) identifies the ideal of relations of $(H,Z)$ with the vanishing ideal of all pairs admitting an intertwiner of vertex ranks $b$. This statement uses the projected incidence and its closure. It makes no claim of generation by a particular list of minors. The single equation $J_b$ is prime, involves both blocks, and each block alone has algebraically independent entries. The graph and extension entries remain independent over the pair. For the equality of ideals, align equal-rank morphisms at all vertices and interpolate the arrows after the change of bases. The interpolation stays in the incidence over the rational function field. Its ideal is nonzero by the generic perpendicularity test, and it lies under the given height-one ideal. Equality followed by evaluation at the other endpoint gives the universal relation.

[Duo.rank_gradient](../ThreeGlobal/BranchGradient.lean) provides a nonzero partial derivative on each side. If $P$ is a second critical packet at the same arrows, the derivative vanishes on joint variations in which the change on $H$ kills $H\cap P$ at the sources and the change on $Z$ lands in $(H+P)/H$ at the targets. The calculation tests the class of
$$
                         M_t\dot H_e-\dot Z_eM_s
$$
for a nonzero intertwiner $M$. The fold obstruction makes the liftable variations a proper subspace, and height one identifies the hyperplane with the kernel of the gradient. This argument does not require a formula for the multiplicity of a factor of a determinant.

The hypotheses of these statements include a common integral chart, an injection into the generic field, a specialization, a moved sheet, a height-one relation ideal on the specialized arrows and a field embedding for transport. Their application is to [divisorial inertia](BranchLean.md), never just two arbitrary solutions having the same limit.

For a nearest ordered pair in a complete component, [PacketChart.pair_regular](../ThreeGlobal/ExchangeOrientation.lean) shows that on one diagonal side every automorphism over that block can be matched on relatively algebraic scalars by an element fixing the ordered pair. The proof separates the two independent diagonal fields and uses the full action on the remaining neighbors of the first point. The corresponding cut is regular in the field sense. Any scalar algebraic over the block field and fixed by the cut stabilizer is already in the block field. [CutRegular.chart_irreducible](../ThreeGlobal/ExchangeOrientationChart.lean) preserves an irreducible equation over this field when the cut is marked by its chart. A polynomial factor, normalized at a nonzero coefficient, has finite orbit and thus algebraic coefficients. That is the descent step used in this lemma.

## 4. A common proof for the two orientations

Write $\Phi_b(H)=[J_b(H,-)]$ on the restriction side, or use $[J_b(-,Z)]$ on the quotient side. The square brackets mean projective class of the coefficient vector. The following implications hold **if** the corresponding weight, observation and differential data are supplied.

| Chosen side | Slot for displacement $v$ | Dependence required | Opposite rule for a rigid cut $I$ |
|---|---|---|---|
| Restriction $H$ | $h-v$ | Depends only on a subobject of that size | If $I$ lies in every kernel of the given size, dependence is through $H/I$ |
| Quotient $Z$ | $v$ | Depends only on the quotient by a subobject of that size | If $I$ contains every subobject of the given image size, dependence is through $I$ |

The quotient side models the annihilator of the image under duality. It keeps the arrows inward. The two tests in a comparison have to use the **same** side and the same generic block. Independently choosing an orientation for each test would leave a gap.

In the proof, a cut is a preserved subspace of weight zero. A quiet interval has no marked simple factor for that weight. A cut is upper if its quotient is quiet and lower if it is quiet. The marks come from nontrivial variations of the coefficient invariant. [The observation tests](../ThreeGlobal/RankObstructionNewQuiet.lean) turn the two kinds of dependence into the corresponding upper and lower cuts.

The [joint support lemma](../ThreeGlobal/RankObstructionPosition.lean) permits an arbitrary pair of witnesses $A_0,B_0$, the first upper for one test and lower for the other, the second with the roles reversed. Take the least simultaneous upper cut $U$ and greatest simultaneous lower cut $I$. Both exist by finite dimension, intersection of upper cuts and sum of lower cuts. Put $A=A_0\cap U$ and $B=B_0\cap U$. These cuts retain their respective properties. Their sum is simultaneously upper, hence $A+B=U$. The two images in
$$
                          (U+I)/I
$$
are nonzero and form a direct sum. Indeed $A\cap(I+B)$ is lower for both systems, hence lies in $I$. If $A\subset I$, both $A$ and the quotient by $A$ would be quiet for the first system. The proof does not require $I\subseteq U$.

A map $U\to M/U$ has quiet image for both weights, so its kernel is simultaneously upper and equals $U$. Dually $I$ is rigid. A map out of the first summand into a conjugate of the second lifts to a map on $U$ modulo the conjugate of $I$. Its kernel is upper for one system by quietness of the image, and for the other because it contains $B$. Thus that map vanishes as well. The [projected derivative argument](../ThreeGlobal/RankObstructionVelocityPair.lean) gives the two extension vanishings. The [star obstruction](../ThreeGlobal/RankObstructionIncompatible.lean) contradicts this pair of nonconstant, mutually perpendicular pieces with no such conjugate map.

On the restriction side the [least supporting cuts](../ThreeGlobal/RankObstructionNewMutual.lean) supply the two witnesses. On the quotient side take the greatest lower cut for each test. It contains all images of the indicated dimension, so the opposite rule makes it upper for the other test. There is no reason for it to be the least such upper cut. The joint proof resolves precisely this issue. [SideTest.mutual_impossible](../ThreeGlobal/RankObstructionDual.lean) includes equal ranks, so it also proves separation within a clique once equality implies dependence.

## 5. The geometric construction

[RankConstruction](../ThreeGlobal/ExchangeRankInduction.lean) is only asked for complete steps with no isolated nearest swap. Given a vertical inertia generator moving $X$ to a nearest neighbor, supply a color of each point and [RankIncidence](../ThreeGlobal/ExchangeRankColor.lean). The color is the projective coefficient value on a marked solution. An auxiliary algebraically closed field of at least countable transcendence degree carries one generic block and the tests. The proof supplies all of the following.

* **Coefficient data.** Supply semistability, a nonzero linear differential annihilating infinitesimal orbit motions and weight-zero extensions, the invariant observation and the appropriate rigid-cut rule. The [observation predicates](../ThreeGlobal/RankObstructionNewObservation.lean) quantify over *all* representations with the specified evaluation, including those reached after splitting and exchanging equal-sized sections. Generic differential vanishing by itself is insufficient.
* **Equality.** Equality of colors is invariant under the action. Equal colors of distinct points imply dependence on the slot of their displacement, including the weight-zero assertion.
* **Comparison of two different swaps.** For every conjugate of the chosen generator, endpoints on the shorter comparison have the same color. For every inertia generator, if two compared endpoints already agree in color and switching one makes the comparison shorter, that agreement persists after switching.
* **Reverse dependence.** Whenever the shorter comparison of two swaps of a generator is nearest, supply the test for the displacement of that generator on the same side, with dependence on the nearest slot.

The [marked comparison proof](MarkedPrime.md) now supplies separate chart genericity, relative height bounds, field transfer for both uses of [Full, §5.3](Full.md), and vanishing minors on the corresponding charts. It also proves separation for a pair of the displacement defining the equation. [The comparison on two graphs](../ThreeGlobal/ExchangeGaugeComparison.lean) works for ordinary and critical pairs. At the latter the [exterior rectangle](../ThreeGlobal/ExchangeExterior.lean) accounts for the one possible lost relation. This permits variation of the other coordinates without assuming joint freeness of the two marked charts. [Equality and specialization](../ThreeGlobal/ExchangeGaugeRules.lean) follow, and the [two tests on a common family](../ThreeGlobal/ExchangeRankTests.lean) give the descent statements.

## 6. Finishing the induction

[RankIncidence.toData](../ThreeGlobal/ExchangeRankColor.lean) uses the central gap theorem to identify full displacement vectors from central distances. A self-dependency would violate the joint obstruction. Two opposite dependencies at different displacements would violate it as well. These consequences give separation and the absence of a two-cycle of dependencies in the exact form needed by [Signed.color_stage](../ThreeGlobal/ExchangeWreathColorStep.lean). The latter rules out a generator moving a clique within its synchronized class. It also handles the residual possibility of complementary subsets using sign transfer and the shorter-comparison rule.

[Problem.full_of_rank](../ThreeGlobal/ExchangeRankInduction.lean) now inducts on the actual number of packets. The noncomplete case needs no rank data. In the complete case an isolated swap suffices on its own. Otherwise take the generator furnished by [vertical inertia](MixedLabels.md), present the smaller quotient with the correct nearest edges, and apply the preceding argument. [schubert_full_of_rank](../ThreeGlobal.lean) transfers the conclusion to both geometric solution planes and incidence points. [`schubert_full`](../ThreeGlobal.lean) applies this result to the proved `rankConstruction` without additional input.

## 7. Review and verification

Separate mathematical readings reconstructed the projector correction, the height-one interpolation, the two orientations and the support argument. They checked that the generic and specialized chart kernels being identified are the **mixed** ones, that the lost ranks agree as vectors, and that individual minimality of the two crossed supports was not presumed. See the [public statements](../three-global-evidence/statements.txt), [explicit consumer](../checks/ThreeGlobalRaw.lean) and [rebuild and kernel replay](../three-global-evidence/verification.txt). These are internal checks. They do not constitute an external review or establish novelty.
