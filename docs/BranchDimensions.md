# Computing the genus as a dimension on the solution curve

Let $Y$ be the incidence of actual solution planes in a general special one-input pencil and let $\pi$ be its projection. The earlier [one-input theorem](../PENCIL.md) gives connectedness, compactness, degree $d$, exactly one double point over each of $B$ branch values and no more complicated fibers. Here a double point means ramification index two on a smooth curve. We explain why the objects computed by [one_input_genus](../Schubert/BGenTheorem.lean) really are the holomorphic differentials and how the Lean proof counts them.

There are three independent ways to recognize the same integer in the project.

* The computation below proves finite dimensionality and calculates $\dim_\mathbb C H^0(Y,\Omega^1_Y)$ by a trace pairing.
* [The cell construction](../Schubert/BGenEuler.lean) gives a finite CW structure with Euler sum $2d-B$ on the same space.
* [The canonical degree argument](../Schubert/BFormCanonical.lean) computes the divisor degree of every nonzero meromorphic one-form. It agrees with the determinant calculation and the classical [Riemann–Hurwitz formula](https://stacks.math.columbia.edu/tag/0C1B).

The first calculation uses neither the other two calculations nor algebraic Riemann–Roch. Basic tools such as analytic charts and the elementary degree-zero result for meromorphic functions are shared. These statements concern the complex analytic curve. The independent [adjunction argument](BranchGeometry.md) concerns its smooth projective algebraic model. The Lean proof requires no comparison theorem between analytic and algebraic sheaf cohomology.

## 1. What is a holomorphic form in this proof?

A point of $Y$ consists of a pencil member and a solution $H$. Locally choose a Grassmannian graph coordinate for $H$. The pencil theorem gives a parameter $z$ centered at the chosen point with the base parameter equal to $z$ or $z^2$. At a branch point the graph coordinate detects the tangent direction. On the clean incidence the graph map is also immersive at the ordinary points. An immersed graph has a local analytic inverse on its image, by taking an appropriate linear coordinate. Hence the [chart transitions](../Schubert/BGenAtlas.lean) are holomorphic with nonzero derivative. The resulting [manifold statement](../Schubert/BGenSurface.lean) uses Mathlib's analytic `IsManifold` on the original point space, with its original topology.

If $z$ and $w$ are two local coordinates, the coefficients of a differential must satisfy
$$
a_z(t)=a_w(w\circ z^{-1}(t))\,(w\circ z^{-1})'(t).
$$
A family of such coefficients is determined by the coefficient at the center of each chosen chart. [Hol](../Schubert/BDiffHolBasic.lean) stores exactly these center values and requires the reconstructed functions to be analytic at the centers. [compatible and Compatible.realize](../Schubert/BDiffIntrinsic.lean) prove both directions of the equivalence with analytic coefficients on the full coordinate domains satisfying the displayed rule on every overlap. Change of atlas is a linear equivalence. [HasGenus](../Schubert/BDiffGenus.lean) requires an atlas to exist, then requires finite dimensionality and dimension $g$ for **every** such graph atlas. This prevents vacuity from a missing atlas or the value convention for the rank of an infinite dimensional space.

Choose an ordinary value $\infty$ outside the images of the finitely many auxiliary Plücker cuts. Denote the resulting affine coordinate, pulled back to $Y$, by $p$. A Möbius change followed by an analytic root of a unit gives normalized local parameters
$$
p=b+t^e\quad(e=1\text{ or }2),\qquad p=t^{-1}\quad\text{over }\infty.
$$
See [model](../Schubert/BHolModel.lean), [normalization](../Schubert/BHolNormalize.lean) and [the atlas identification](../Schubert/BHolCharts.lean). The abstract `Cover` data alone do not assert compatibility with arbitrary complex charts. The geometric application supplies a `Model` and identifies the chart germs with those used in the computation.

## 2. A basis adapted to pole orders

Let $S_n$ consist of functions holomorphic away from the $d$ points of $p^{-1}(\infty)$ with pole order at most $n$ at each. Store the value over an infinite point as the value of the extension of $t^nf$ at zero. These $d$ values form the leading vector $v_n(f)$. Thus the same meromorphic function represented at a larger height has a different storage convention at infinity. For $n>0$ the kernel of the leading map represents $S_{n-1}$. At height zero, compactness, connectedness and the maximum modulus principle give only constants.

At some common height all leading vectors are attainable. Indeed, Plücker coordinates separate the solution planes in the marked fiber. Divide linear Plücker forms by a fixed transverse Plücker section missing the fiber. Multiply by a polynomial in $p$ vanishing at the base images of the denominator zeros. This clears the finite poles, and a monic polynomial leaves the desired leading values unchanged. For each distinguished point take a product of pairwise separating sections to prescribe the corresponding coordinate vector. The empty product handles $d=1$. See [model_ample](../Schubert/BHolAmple.lean) and [separation](../Schubert/BHolSeparate.lean).

Choose $f_j\in S_{r_j}$ for $1\le j\le d$ with independent leading vectors and least possible $\sum r_j$. An exchange argument gives
$$
v_n(S_n)=\operatorname{span}\{v_{r_j}(f_j)\mid r_j\le n\}.
$$
For the inclusion from left to right, any nonzero coefficient of a higher vector would let us replace that vector and decrease the sum. For the reverse inclusion multiply by powers of $p$ to raise the height. Therefore exactly one $r_j$ is zero, and
$$
\dim S_n=\sum_j\max(n+1-r_j,0).
$$
The proof in [BHolBasisMin](../Schubert/BHolBasisMin.lean) and [BHolBasis](../Schubert/BHolBasis.lean) proves finite dimensionality first. The individual heights need not be known to compute the genus.

## 3. Why no extra discriminant zeros occur

For a finite fiber use the rows $(f_j(y))_j$ at its distinct points, and at its double point, if present, add the row of first derivatives in the local parameter. This square matrix is invertible. A nonzero null vector would give a relation with largest participating height $N$. Multiply each participating term by $(p-b+1)^{N-r_j}$. This aligns the heights, preserves all fiber values, and preserves first derivatives at the double point since $dp=0$ there. Divide the resulting function by $p-b$. Its vanishing at ordinary points and double vanishing at a ramified point make the quotient holomorphic over the fiber. At infinity it has height at most $N-1$ and the same nonzero leading combination, contradicting minimality. If $N=0$, the relation is a constant vanishing on a nonempty fiber. See [the jet argument](../Schubert/BHolBasisJet.lean).

On ordinary finite fibers form the square of the determinant of the evaluation matrix. The square is independent of the ordering of the sheets. At a branch value $b$, the two rows over $b+t^2$ have parameters $t,-t$. Subtract and divide the difference by $t$. The resulting matrix is invertible at zero by the preceding argument, including the other $d-2$ rows. The squared determinant is even in $t$ with order two, so as a function of the base parameter it has a simple zero. At infinity scaling column $j$ by $t^{r_j}$ gives an invertible limiting matrix. Thus the only pole has order $2\sum_j r_j$ if this sum is positive. The [degree-zero theorem](../Schubert/BValDegree.lean) on the sphere yields
$$
\boxed{B=2\sum_j r_j.}
$$
This is [Cover.disc](../Schubert/BHolDisc.lean). The jet condition matters. An arbitrary choice of primitive coordinate can have extra collisions, as the [degree-five example](BranchControl.md) demonstrates.

## 4. Trace detects exactly the holomorphic forms

On the ordinary affine locus write a differential as $\lambda\,dp$. At finite $b$ it extends precisely if $t^{e-1}\lambda$ extends. At infinity $\lambda/t^2$ must extend. In [Omega](../Schubert/BDiffData.lean) the exceptional values of the raw function are set to zero and the tests apply to its punctured germs. The [linear equivalence with actual forms](../Schubert/BDiffHol.lean) restores the unique analytic coefficients at those points.

On ordinary finite fibers set
$$
T_j(b)=\sum_{p(y)=b} f_j(y)\lambda(y).
$$
On that locus the invertible evaluation matrix recovers every coefficient. At a branch value put $b'=b+t^2$. Replace one of the paired rows by its difference from the other, divided by $t$. The dual change replaces the two unknown coefficients by
$$
\lambda(t)+\lambda(-t),\qquad t\lambda(-t)
$$
up to the choice of which row is replaced. If $t\lambda(t)$ extends then both new quantities extend, by cancellation of opposite polar terms. Conversely the new equations and the nonsingular limiting matrix show that $t\lambda(t)$ extends. The ordinary companion coefficients extend too. The even germs descend through $t\mapsto t^2$, giving the equivalence with analytic trace functions on the entire affine base. See [the paired-row transformation](../Schubert/BDiffBranchMatrix.lean) and [the branch calculation](../Schubert/BDiffBranch.lean).

At infinity use the invertible limiting evaluation matrix again. The conditions become extension of $t^{r_j}T_j(1/t)/t^2$ at zero. An entire function with this condition is a polynomial of degree at most $r_j-2$, hence zero when $r_j<2$. Both implications and linear bijectivity are needed. [Least.trace_equiv](../Schubert/BDiffRegularEquiv.lean) establishes this, using [the polynomial characterization](../Schubert/BDiffPoly.lean).

Finally,
$$
\boxed{\dim_\mathbb C H^0(Y,\Omega^1_Y)
 =\sum_j\max(r_j-1,0)
 =1-d+\sum_j r_j
 =1-d+B/2.}
$$
The middle equality uses the unique zero height. It also gives $r_j\le g+1$, so $\dim S_n=dn+1-g$ for every $n\ge g$. See [the Hilbert function](../Schubert/BHolGrowth.lean) and [analytic_hurwitz](../Schubert/BDiffGenus.lean). These computations apply to a chosen ordinary fiber. They do not determine the entire splitting type from $d,g$ alone.

## 5. Two other checks on the geometric meaning

For the [topological argument](../Schubert/BGenEuler.lean) put the finite branch set on a circle and use its points and an extra ordinary point as vertices. Lift the two faces and all open edges to the cover. Each face and edge has $d$ lifts. Each ordinary vertex has $d$ preimages, and a branch vertex has $d-1$. The total Euler sum is $2d-B$. The proof constructs the closed characteristic maps, using compactness and connected cluster sets to extend face lifts. The formal statement supplies a finite CW structure and its cell sum. No theorem about invariance of Euler characteristic under arbitrary changes of CW structure is required.

For the [canonical-degree argument](../Schubert/BFormCanonical.lean), use the alternating form on the two-dimensional space defining the pencil. If $w$ spans the moving intersection line and $\ell$ is a transverse linear test, set $\mu=w/\ell(w)$. The form $\psi(\mu,d\mu)$ has order $e-1$ minus twice the order of this test. The sum is $B-2d$. The ratio of two nonzero meromorphic forms is a scalar meromorphic function, so their total orders agree. The proof includes existence of a form, finite support of the order function, [comparison with Mathlib orders](../Schubert/BFormMathlib.lean), and [repair of punctured representatives](../Schubert/BFormRepair.lean).
