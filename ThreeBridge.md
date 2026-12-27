# From Schubert incidence to Galois monodromy

**Subsequent result.** [Duality and ordered pairs](ThreeDuality.md) extends the theorem to $\min(k,n-k)\le 3$ and proves that double transitivity suffices in every Grassmannian. This note describes the earlier step.

**Lean 4.37.1 · Updated 26 December 2026**

[Lean proves full symmetric Galois monodromy](ThreeGlobal.lean) for arbitrary positive-degree Schubert problems with $k\leq 3$ over algebraically closed constants of characteristic zero. The theorem is `ThreePlane.Place.schubert_symmetric`. It applies to the closed Schubert incidence scheme and to the solution planes. The [argument at infinity](ThreeInfinity.md) proves the field assertion used in the last step.

Start with the [final Lean statement](ThreeGlobal.lean), the [printed signatures and dependency checks](three-global-evidence/statements.txt) and the [kernel replay](three-global-evidence/verification.txt). The [independent incidence review](ThreeFinalReview.md) and [independent inertia review](ThreeInertiaReview.md) check the interpretation of the formal statements. These are internal reviews of the earlier stages. The [consumer check](checks/ThreeGlobalGuide.lean) expands the two actions and their simultaneous realization.

## Which family and which group?

Let $K$ be a field of characteristic zero. For geometric monodromy take $K=\mathbb C$ or another algebraically closed field of characteristic zero. Let $n=k+m$. For a finite index set $I$, take partitions $\lambda^i$ with at most $k$ rows and row lengths at most $m$, with $\sum_i|\lambda^i|=km$. Write

$$
R=K[x_{ijr}\mid i\in I,\ 1\le j<r\le n],\qquad
B=\operatorname{Spec}R,\qquad F=\operatorname{Frac}R,\qquad E=\overline F.
$$

The letter $j$ in $x_{ijr}$ indexes the column. The variable occupies row $r$ of the lower unitriangular matrix $G_i$. Its first $p$ columns span the $p$th flag step $F^i_p$. Thus $B$ is the product of the big cells of the full flag varieties. This gives the expected function field using exactly the independent strict entries. The construction in Lean is over this affine base. It does not require a new scheme of flags glued along a global atlas.

For $p_{ij}=m+j-\lambda^i_j$ with $1\le j\le k$, put
$$
X=\{(b,H)\in B\times\operatorname{Gr}(k,n)\mid
  \dim(H\cap F^i_{p_{ij}}(b))\geq j\},\qquad f:X\longrightarrow B.
$$

This notation for points stands for the scheme defined by the minors of size $k-j+1$ of $H\to K^n/F^i_{p_{ij}}$. The Lean indices start at zero. The Grassmannian constructor indexes by quotient rank $m$. The projection is `schubertMap`. The conditions come from the same matrices over every test ring. There are no auxiliary marked intersection lines in the fiber.

Let $D$ be the set of geometric generic points of $f$, written as maps $\operatorname{Spec}E\to X$ over the fixed generic map to $B$. Write $d=|D|$. Positivity means there is at least one generic solution. The code does not take a Littlewood–Richardson count as input. The group is the permutation image of $\operatorname{Aut}_F(E)$. When the constants are not algebraically closed this is an arithmetic action. Comparison with analytic path lifting has not been formalized.

## What the kernel checked

**Identification.** For any rank with $n=k+m$, precomposition by $\operatorname{Spec}\sigma$ on $D$ corresponds to applying $\sigma$ to every coordinate of every vector of a solution subspace. [Points](ThreeBridge/Points.lean) defines the first action directly. [SchemeAction](ThreeBridge/SchemeAction.lean) proves `incidence_equivariant`. No inertia claim or double transitivity is used to define either action.

**Height one and monodromy.** Assume $k\le3$, the partition hypotheses above and positivity. Then the following hold.

1. The geometric generic fiber is finite and its Galois action is transitive. [Free](ThreeGlobal/Free.lean) and [Conclusion](ThreeGlobal/Conclusion.lean) remove the need to supply any specialization for this conclusion.
2. Over every height-one point $b$ of $B$, the pullback to $\operatorname{Spec}\mathcal O_{B,b}$ is integral and finite flat with a coordinate algebra that is a normal domain. This is [`incidence_normal_trait` and `incidence_finite_flat`](ThreeBridge/CensusFlat.lean). It makes no assertion of normality at arbitrary higher-codimension points.
3. For any algebraically closed field of definition $L$ of the geometric point over $b$, let $e$ be the number of distinct solution planes over $L$. Then
$$
d=e+\mathbf 1_{\{X_{\bar b}\text{ is nonreduced}\}}.
$$

   The condition is equivalent both to two distinct lifts over $L[\epsilon]/(\epsilon^2)$ reducing to the same solution at fixed flags and to $e<d$. See [Monodromy](ThreeBridge/Monodromy.lean) and [Reduced](ThreeGlobal/Reduced.lean). The latter tests `AlgebraicGeometry.IsReduced` of the actual pullback. Height one refers to the kernel of evaluation of **all** flag-cell coordinates. A numerical tuple over the complex constants typically has much higher codimension.
4. A nonreduced geometric fiber at such a point gives an element exchanging exactly two sheets and fixing every other sheet, in both actions. If $d$ is prime, the image is $S_d$ under this one additional existence hypothesis. [`prime_nonreduced`](ThreeGlobal/Symmetry.lean) uses transitivity. For general $d$, a swap together with double transitivity also suffices. Transitivity alone with a swap does not suffice in composite degree.
5. **Every** absolute inertia element at **every** such point and every prolongation acts trivially or by a single transposition. [`every_inertia`](ThreeGlobal/Every.lean) is stronger than the existence of a swap for a given collision. It does not specify that each nonidentity field automorphism moves a sheet.

6. **Over algebraically closed constants**, both actions realize every permutation of $d$ sheets. The [new divisor criterion](ThreeGlobal.lean), `nonreduced_divisor_iff`, gives a nonreduced geometric fiber at some height-one point exactly when $d>1$. The point may require extending the constants. It need not be a prescribed specialization.

## How the passage works

* [Closed](ThreeBridge/Closed.lean), [Ideal](ThreeBridge/Ideal.lean) and [Scheme](ThreeBridge/Scheme.lean) construct $X$ on the Grassmannian atlas and prove that the ideal commutes with arbitrary scalar extension. Field points recover the intersection inequalities. On finite-type algebras the functor retains all nilpotents. [FiberPoints](ThreeBridge/FiberPoints.lean) uses a common complement for finitely many solutions and lifts the projections on direct summands. [Model](ThreeBridge/Model.lean) derives the algebra isomorphism by evaluating the comparison on the two representing algebras. Equality of geometric sets alone would lose the tangent at a double point.
* The preceding three-plane formalization supplies finiteness of the geometric solutions at a divisor, uniqueness of a possible critical plane and the calculation with the graph minors. [Finiteness](ThreeBridge/Finiteness.lean) uses properness to extract the whole finite model. [Census](ThreeBridge/Census.lean) compares its length with the count of distinct points. [CensusCell](ThreeBridge/CensusCell.lean) removes the extra upper triangular parameters used in testing transversality.

* The source assumptions that appeared in the first version of the implication are discharged by [`schubert_parametrized`](ThreeBridge/Domains.lean), valid without the bound on $k$. Over a local test ring above $b$, complete a basis for the solution to $T\in\mathrm{GL}_n$ with first $k$ columns $X_0$. The exact ranks in the residue field lift by unit minors to adapted bases $X_0B_i$. Choose $S_i=G_i^{-1}T\operatorname{diag}(B_i,1_m)$. Column $j$ of its first $k$ columns vanishes below row $p_{ij}$. This is [PackedFrame](ThreeBridge/PackedFrame.lean).
* Replace $T,B_i,S_i$ by universal matrices, retaining the prescribed zeros. [Detector](ThreeBridge/Detector.lean) localizes the polynomial ring at elements that are units in all the tests. There is a test because the proper projection contains the generic point in its image. This yields one normal domain. For $Z_i=T\operatorname{diag}(B_i,1_m)S_i^{-1}$, the leading principal minors are units because $Z_i$ specializes to $G_i$. [Lower](ThreeBridge/Lower.lean) extracts a lower unitriangular $L_i$ with $L_i^{-1}Z_i$ upper triangular. This preserves the required zeros and recovers the given $G_i$ at the tests. [Detects](ThreeBridge/Detects.lean) thus gives the required map back to the original cell, including its coefficients.
* Take each source stalk over $b$ as a test. The maps from the entire finite algebra $S$ into its localizations at maximal ideals factor through this **same** normal domain. [Factor](ThreeBridge/Factor.lean) and [FactorScheme](ThreeBridge/FactorScheme.lean) deduce an embedding and descend divisibility by checking the principal ideal at every maximal ideal. This proves the needed normality of $S$. The [earlier audit](ThreePassageAudit.md) includes a quartic warning about inferring a swap from a point count when normality is absent.
* [Place](ThreeGlobal/Place.lean) and [Stage](ThreeGlobal/Stage.lean) reduce the generic solutions onto the special ones using **one fixed** residue map on the integral closure of the base DVR in $E$. Every automorphism preserving that reduction acts within its fibers. With at most one lost sheet, the only possible nonsingleton fiber has size two. This proves the asserted uniform restriction on inertia.

## Why divisorial inertia suffices

Let $\mathcal I$ be the union of the absolute inertia groups at the height-one primes of $R$, using every prolongation. [Definition](ThreeGlobal/Definition.lean) requires equality after reduction on **all** integral elements. Merely preserving the prime would allow the larger decomposition group.

The [fixed-field reduction](ThreeGlobal.lean), `ThreePlane.Place.symmetric_of_fixed_field`, needs the following field assertion.
$$
\forall z\in E,\quad
  (\forall \sigma\in\mathcal I,\ \sigma z=z)\ \Longrightarrow\ z\in F.
$$
[Fixed](ThreeGlobal/Fixed.lean) proves that this gives finite agreement with any automorphism by products of inertia elements. [Symmetry](ThreeGlobal/Symmetry.lean) needs agreement on just the finitely many pivot coordinates of a plane. Thus the subgroup generated by inertia is transitive and generated in this action by swaps. [Group](ThreeGlobal/Group.lean) proves the resulting full symmetry. No proof of double transitivity or prior choice of a branch divisor is required on this route.

**Alternative classical route.** Over $\mathbb C$ the displayed assertion follows from established results. An element fixed by all inertia has the same property for all its conjugates, since all prolongations are used. Its finite Galois closure therefore has trivial inertia at each height-one prime. Apply the [inertia description for a normal integral base](https://stacks.math.columbia.edu/tag/0BTD) locally to the DVRs. The finite normalization is étale in codimension one. [Purity of the branch locus](https://stacks.math.columbia.edu/tag/0BMB) extends this across the regular affine space. By [Riemann existence, Milne, Theorem 3.4](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=28), a connected finite étale cover there has degree one since complex affine space is contractible. These inputs complete the mathematical implication over $\mathbb C$. They have not been imported as formal axioms.

The [inertia review](ThreeInertiaReview.md) gives an alternative algebraic argument by induction on variables and explains the lifting of finite inertia. The fixed-field assertion fails in general over nonclosed constants. Inertia fixes algebraic constants, for example $\sqrt 2$ over $\mathbb Q$. This is why the fixed-field and full-symmetry theorems use algebraically closed constants.

**Formal proof by differentiation.** [Absolute](ThreeGlobal/Absolute.lean) proves the lifting statement using a fixed reduction. [Trace](ThreeGlobal/Trace.lean) eliminates the other embeddings by squared differences. [Reassemble](ThreeGlobal/Reassemble.lean) and [AffineDerivative](ThreeGlobal/AffineDerivative.lean) give integrality and inertia-fixity of every iterated coordinate derivative. [Descent](ThreeGlobal/Descent.lean) turns a length bound for nonvanishing words on each element into descent over algebraically closed constants.

[ScaledInfinity](ThreeGlobal/ScaledInfinity.lean) now constructs the full integral closure at infinity and proves this bound. The [DVR argument](ThreeGlobal/DvrStability.lean) treats ramified primes. Two checked proofs supply separation, using [an orbit product](ThreeGlobal/ScaleSeparation.lean) and [the minimal polynomial over a field with a new indeterminate](ThreeGlobal/ScaleMinpoly.lean). The [proof note](ThreeInfinity.md) explains why one prolongation is insufficient. The resulting fixed-field equality gives finite agreement on the flag chart.

A useful check of this implication is the branch criterion. If all divisorial geometric fibers were reduced, each [specialization map](ThreeGlobal/Every.lean) would be bijective by the count formula. Every inertia generator would then act trivially. Finite agreement and transitivity would give $d=1$. Conversely a nonreduced divisorial fiber gives a swap of distinct planes.

The conclusion concerns the generic full-flag problem. This proof does not treat arbitrary partitions with $k>3$, restriction to pencils with arbitrary partitions, or comparison with analytic loops.

## Checks and reproduction

The [original comparison](three-bridge-evidence/verification.txt) covered the 248-module bridge. The [current verification](three-global-evidence/verification.txt) covers all **918 modules** in the `ThreeGlobal` dependency graph. It checks the dependencies of 8,329 theorem declarations and replays 11,354 constant entries in a kernel environment containing only external imports. Counts include generated auxiliaries and repeated declarations. The [explicit consumer](three-global-evidence/explicit.txt) reports 11,333 distinct entries. The standard replay filter excludes a partial recursion helper and an unsafe constructor-index helper. A separate traversal from the audited statements followed 74,360 constants and rejected any dependency on either excluded helper. The only permitted axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The [source hashes](three-global-evidence/sources.json) record the working tree at verification. The latest run reuses 902 modules from the earlier clean build after checking all unchanged sources, imports and compiled files. It compiles every affected module, runs all consumers and repeats the full replay. See the [verification guide](README.md#local-verification) to reproduce it from source. See the [independent audit](docs/UniformAudit.md) for the separate checks on hypotheses, action and scheme. Lean and Mathlib are trusted dependencies.

With elan, Git, Lake and Python 3.11, run from the repository root. The first command obtains the pinned dependency cache if needed. The second rebuilds the **complete** closure from source and reruns the signature, axiom and replay checks without requiring a previous project build.

~~~text
lake exe cache get ThreeGlobal.lean
lake env python -B checks/verify_three_global.py
~~~

The default Lake targets build the special Schubert and pencil libraries. Use the command above for the flag-cell proof. The saved verification hashes describe the verified Windows snapshot. Git can normalize line endings in the toolchain and Lake configuration files. The separate [bridge verifier](checks/verify_three_bridge.py) reproduces the smaller closure if desired.

The [independent example family](ThreeFinalReview.md) has a forced line and four incidence conditions, giving a companion matrix in a quotient. The [exact test](ThreeControls/bridge_points.py) substitutes the actual lower flag matrices in the rank minors in degrees 2, 3 and 4, checking the eigenline parameter, the first derivative and the polynomial gcd. The [output](ThreeControls/bridge_points.txt) is supplementary. The specialized rational examples do not themselves prove a generic height-one statement. The [earlier two-chart test](ThreeControls/double-and-simple.md) uses Gröbner bases on the full graph variables.

~~~text
python -B ThreeControls/bridge_points.py
python -B ThreeControls/double_and_simple.py
~~~

Both controls use SymPy 1.12. The [initial passage audit](ThreePassageAudit.md) and [parameter review](ThreeParameterReview.md) describe intermediate versions. The [incidence review](ThreeFinalReview.md) and [inertia review](ThreeInertiaReview.md) predate completion of the [infinity proof](ThreeInfinity.md). No claim of publication priority is made.
