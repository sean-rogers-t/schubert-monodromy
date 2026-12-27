# The two geometric rank tests

The [marked prime](MarkedPrime.md) gives a polynomial in two families of arrows. For the chosen nearest equation and orientation, equality of coefficient lines at ordinary solutions forces rank descent. The obstruction to mutual descent first separates solutions inside each nearest clique. This note explains how to obtain a well-defined line where the coefficients are nonzero, why their derivatives give the required tests and how the common exterior block enters the argument. The results below are project deductions verified by Lean. The names are in `ThreePlane.Exchange`. No priority or outside review is asserted.

## 1. A single determinant character for every extension

Use the inward star throughout. Let $H,Z$ be the restriction and quotient families on a rank divisor. Let $J$ generate their joint ideal of relations and belong to the intrinsic incidence ideal for vertex rank vector $b$. Thus it vanishes at **every** pair supporting a witness $F$ of that exact rank vector. Write $(U H)_e=U_t H_e U_s^{-1}$ for an arrow $e:s\to t$. In characteristic zero [RankDivisor.covariance](../ThreeGlobal/ExchangeCovariance.lean) supplies integral vertex vectors $\sigma,\tau$ such that
$$
 J(U H,V Z)=\left(\prod_v\det(U_v)^{\sigma_v}\right)
             \left(\prod_v\det(V_v)^{\tau_v}\right)J(H,Z)
$$
on arbitrary families over each field extension in the formalization. The same exponents work for all fields and all evaluations. The exponents need not be unique at zero-dimensional vertices.

* The transformed witnesses are $FU^{-1}$ and $VF$. Multiplying back gives equality of ranks at **every** vertex. Evaluating the transformed equation at the divisor's generic point shows divisibility by $J$. Applying the inverse substitution and cancelling $J$ shows that the multiplier is a unit, hence a scalar. Membership in the intrinsic incidence ideal is essential for the first step. See [witnesses](../ThreeGlobal/ExchangeCovWitness.lean) and [substitutions](../ThreeGlobal/ExchangeCovAction.lean).
* Over the constants a transvection is conjugate to its square by scaling one row by two. Its multiplier is therefore one. For a scaling of one basis vector read a single nonzero coefficient of $J$. The multiplier is an integral power with exponent the corresponding signed count in that monomial. Permutations identify all exponents at one vertex. [Matrix generation](../ThreeGlobal/ExchangeCovMatrix.lean), the [coefficient argument](../ThreeGlobal/ExchangeCovExponent.lean) and [vertex assembly](../ThreeGlobal/ExchangeCovCharacter.lean) give the determinant character.
* For [extension of scalars](../ThreeGlobal/ExchangeCovExtension.lean) compare the two families $W_e U_s$ and $U_t W_e$. Clear negative determinant powers and multiply both sides by an extra product of determinants. The identity then holds for singular matrices too. All variables are free over an infinite field, so this is a polynomial identity. Extend the coefficients, return to invertible matrices, and cancel. The family $W$ and the opposite block have no genericity requirement.

Changing frames of the evaluated family thus gives associated polynomials in the remaining variables. Even at the zero polynomial the equality up to a unit is meaningful. A projective point is used only with a separate nonvanishing proof.

## 2. A weight, a differential and an observation

Let $M$ denote whichever block is being tested and put $P_M(Y)=J(M,Y)$ in the corresponding order of variables. Use $\omega(c)=\sum_v c_v\sigma_v$, or $\tau$ on the quotient. For a preserved family of subspaces $I$, scale $I$ by $t$ using vertex projections. The diagonal blocks stay fixed and the extension block is multiplied by $t$. The coefficient identity for $t\ne0$ compares a polynomial in $t$ with $t^{\omega(\dim I)}P_M$. If $P_M\ne0$ the exponent cannot be negative. At weight zero, evaluating at zero gives equality with the split representation even for a special family. See [scaling](../ThreeGlobal/ExchangeObserveScale.lean) and [the weight](../ThreeGlobal/ExchangeObserveWeight.lean).

At a generic point $(M,y)$ of the mixed divisor, $P_M(y)=0$ and $P_M$ is a nonzero polynomial. A partial in each of the two sets of variables survives modulo the prime by characteristic zero and strict degree drop. The test on an arrow variation $D$ is
$$
                 \left.\frac{d}{dt}P_{M+tD}(y)\right|_{t=0}.
$$
It is nonzero as a linear functional. To check the orbit tangent, compare the paths $M_e(1+tX_s)$ and $(1+tX_t)M_e$ for all but finitely many $t$. Clear the scalar by evaluating also at a nonroot, then differentiate the cross product at zero. This kills the infinitesimal change of frame. Weight-zero extension variations are killed by the splitting identity.

The observation is **the entire polynomial** $P_N$. Acceptance means $P_N(y)=0$, which includes the zero polynomial. [MixedAt.gradient and observation](../ThreeGlobal/ExchangeObserveTest.lean) keep track of this distinction. For the finite perturbation test, $P_N=P_M$ is nonzero, so vanishing coefficient minors imply acceptance of the new family even if its polynomial becomes zero.

## 3. Why a marked weight is zero

Proportional coefficient vectors along pure extensions do not by themselves rule out a zero vector at the split family. [Covariant.weight_zero_of_extension](../ThreeGlobal/ExchangeWeight.lean) uses freeness of a pointed chart.

Use a mixed prime and an algebraically independent tested family $M$ with free pointed chart coordinates $x$. Require vanishing of the coefficient minors for **every** pure extension change at the mark. Choose the projection $U_v=\mathrm{incl}_v(x)\,\mathrm{retract}_v$ supplied by [Chart.prescribe_kept](../ThreeGlobal/ExchangeWeightDeriv.lean). Project a **constant** family of arrows to a pure extension $W$. At $M+cW$, derivations of the entries together with the one direction $W$ span all variations. Indeed differentiating the window conditions shows that the derivative of $W$ preserves the mark. A derivation given by the free pointed chart cancels this correction while fixing the projection. The residual variation of $c$ lies in the one extra direction.

The entry ideal of the varied family is consequently principal. If $P_{M+cW}=0$, the generator would divide every coefficient of $J$ and hence $J$ itself. Primality and dependence on the opposite variables exclude this. See [the one-direction argument](../ThreeGlobal/ExchangeWeightLine.lean) and [the prime argument](../ThreeGlobal/ExchangeWeightPrime.lean). By the minors, a fixed nonzero coefficient at $M$ stays nonzero along that line. Over the algebraically closed test field it must be constant. Polynomial continuation from the constant arrow families permits the particular variation cancelling the whole extension. Thus a nonzero coefficient survives at the split family. Scaling that family gives weight zero.

**Why the projection matters.** Even for one arrow a projection chosen using the off-diagonal block can fail. Let $A,B$ be two-by-two lower unitriangular matrices with independent lower entries and take
$$
M=B\begin{pmatrix}t&u\\0&v\end{pmatrix}A^{-1}
$$
with $t,u,v$ further independent parameters. Mark the first columns of $A,B$. This is a free chart. The entries of $M$ together with the lower entry of $A$ recover all five parameters. The projection $A\left(\begin{smallmatrix}1&u\\0&0\end{smallmatrix}\right)A^{-1}$ onto the source mark has upper-right entry $u=M_{12}$. Prescribing the mark-preserving variation $BE_{12}A^{-1}$ forces $D(M_{12})=1$. No such derivation can freeze this projection. The chart-selected projection avoids this obstruction.

## 4. The two orientations

The universal predicate [Depends](../ThreeGlobal/ExchangeGaugeDepend.lean) concerns every preserved mark of a specified dimension over every extension. It asks for coefficient minors. In the witness test, `Fixed` requires infinitesimal rigidity of the preserved mark $I$. In the kernel case $I$ must lie inside **every** preserved subspace of the kernel rank. In the image case it must contain **every** preserved subspace of the image rank. These bounds apply in particular to the witness at hand. The [free chart argument](../ThreeGlobal/ExchangeObserveRigid.lean), [conjugate comparison](../ThreeGlobal/ExchangeObserveConjugate.lean) and [continuation](../ThreeGlobal/ExchangeObserveDepends.lean) promote the witness calculation to this predicate.

| Tested family | Key for a witness of rank $b$ | Perturbation retaining the witness at a fixed mark | Perturbation used for comparison |
|---|---|---|---|
| Restriction | $\dim H-b$ | Image inside the mark, which is in the kernel | Kills the mark |
| Quotient | $b$ | Kills the mark, which contains the image | Image inside the mark |

These are [kernel_test and image_test](../ThreeGlobal/ExchangeObserveRank.lean). Both use the original arrow directions. For arbitrary target marks in [Depends.of_mark](../ThreeGlobal/ExchangeGaugeDepend.lean) choose [one common graph chart](../ThreeGlobal/ExchangeGaugeCommon.lean) over the infinite base for the given mark and the target mark. The same argument works when the marks live over different fields. Promotion requires agreement for all allowed variations at a free mark, with the free-chart comparison available in each chart representing it. One perturbation at one representation is insufficient.

## 5. The exterior rectangle

For a pair of packets $H,P$ let $I=H\cap P$ and $S=H+P$. The exterior rectangle goes from $I$ to the quotient by $S$. Surjectivity of its rectangular differential is equivalent to solving arbitrary ambient arrow variations modulo motions taking $I$ into $S$. Inclusions and quotient maps with a retraction and section give both directions of comparison.

At a critical pair over the **same height-one ambient arrow tuple**, the two proper attained spaces coincide in one hyperplane. Motions carrying $I$ into $S$ are sums of motions preserving the two packets. Solvability would therefore put every motion in the common hyperplane. For an ordinary pair the rectangle is solvable. When the sum dimensions agree at every vertex, independence of the critical rectangle would transport solvability from the ordinary one. [DivisorAt.exterior_dependent](../ThreeGlobal/ExchangeExterior.lean) excludes that independence. It proves dependence of the joint tuple, without assuming independence between critical components.

## 6. Dependency diagram

```text
intrinsic incidence ideal + generic divisor
    ├── exact rank under frame changes → two determinant characters
    │       ├── scaling → semistability and splitting
    │       └── orbit derivative + mixed partials → gradient and observation
    ├── free pointed charts + pure extensions → weight zero
    └── witness and conjugates + common chart → universal coefficient minors
                         ↓
                  kernel_test / image_test

ordinary rectangle + height-one attained hyperplane
                         ↓
                  exterior_dependent
```

The [explicit consumer](../checks/ThreeGlobalRaw.lean) walks the proof dependencies separately from the [kernel replay](../three-global-evidence/verification.txt). Internal cross-checks included the two witness directions, conjugation by a diagonal scaling, singular matrices after clearing denominators, zero coefficient vectors and the rank of the rectangular differential. The ambient height-one condition matters for the critical comparison. Arbitrary evaluations of `Depends` require no such condition.
