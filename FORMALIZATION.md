# Full symmetric monodromy for special Schubert problems

## Genus and branch values

The [genus guide](GENUS.md) gives a uniform formula in ordinary Schubert numbers, the exact comparison between moving choices and a test for genus zero. [GenusGuide.lean](GenusGuide.lean) prints the statements and evaluates examples. See [VerifyGenus.ps1](VerifyGenus.ps1) for the integrated build and replay and the [verification record](verification-genus.txt) for the checks performed.

## One moving input

[Special.one_input](Schubert/PenTheorem.lean) is the numerical theorem for an arbitrary moving index, including a maximal condition. Fix the other planes generally and then choose a general pencil in that index. The actual degree-$d$ solution covering of the pencil away from its branch values has full symmetric monodromy. At every branch value exactly one point has local power two, and the remaining points have local power one. The branch set is empty exactly in degree one.

Read the [pencil proof and audit guide](PENCIL.md) for the geometry, the precise scope, and the independent controls. The first block in [Guide.lean](Guide.lean) prints the statements and definitions, including the order of choices, the actual loop action and the analytic normal forms. [PenChecks](Schubert/PenChecks.lean) checks both ends of the maximal-condition range.

## The unrestricted problem

Start with [Special.schubert](Schubert/SpecialSchubert.lean). The statement takes natural numbers $k,m,s$, a list $a$ indexed by $\operatorname{Fin}(s)$ and precisely the numerical hypotheses below. The theorem for arbitrary finite index sets is [Special.direct](Schubert/SpecialDirect.lean). [Special.main](Schubert/SpecialTheorem.lean) also records the unique multiple of the point class and the codimension of the nonfinite locus. [Guide.lean](Guide.lean) lists the declarations in proof order. Sections 37–44 collect the conclusions.

### Global result

Let $k,m\ge 1$, $1\le a_i\le m$ and $\sum_i a_i=km$. Put $h_i=m+1-a_i$ and $V=\mathbb C^k\oplus\mathbb C^m$. A tuple $b=(K_i)$ in $B=\prod_i\operatorname{Gr}(h_i,V)$ asks for all $k$-planes $H\subset V$ with $H\cap K_i\ne 0$ for every $i$. Set
$$
d=\int_{\operatorname{Gr}(k,k+m)}\prod_i\sigma_{a_i}.
$$
The integral is computed in the explicit integral Schubert presentation described below. It is positive. On the open, nonempty, path-connected space of transverse tuples the actual incidence projection is a covering. For **every** base tuple, its monodromy homomorphism from the topological fundamental group is surjective onto the permutation group of all the solution subspaces. Each fiber has $d$ solutions, so this gives $S_d$ in any numbering.

* If $d>1$, the reduced closure of the branch locus over the maximal finite open $B^f$ is an irreducible rational divisor. Its counterpart on the marked source maps isomorphically to it over a dense open. The unique ramification above a general branch input has index two. The fiber has $d-1$ distinct solutions and length-weighted degree $d$. One local algebra is $\mathbb C[\varepsilon]/(\varepsilon^2)$, and the other solutions are étale.
* The degree is one exactly when $s\le k+1$ or at least $k-1$ conditions are maximal, meaning $a_i=m$. The projection is then étale throughout $B^f$, with empty branch locus there. The action on one object is the full trivial group. [Special.remove_maximal](Schubert/SpecialChern.lean) allows simultaneous removal of any selected maximal conditions leaving positive plane dimension. [MaximalExpand](Schubert/MaximalExpand.lean) gives the geometric construction. The full theorem includes the case of $k$ maximal conditions.

### How to read the formal statement

| Definition or result | Mathematical content |
|---|---|
| [Space, Transverse, Locus, Incidence, project](Schubert/AnalyticProblem.lean) | The base consists of actual tuples of planes. Every solution has line intersections and passes the intrinsic velocity test. There is no count or chart assumption in this open. |
| [Analytic.transverse_dual](Schubert/UnmarkedJacobian.lean) | The same condition means that every based lift of any solution through the unmarked determinant equations with inputs fixed over the dual numbers is constant. |
| [Analytic.Plane.euclidean](Schubert/AnalyticPlaneChart.lean) | At every plane the quotient topology from all frames has a graph chart homeomorphic to a complex vector space. |
| [Analytic.action](Schubert/AnalyticTransfer.lean) and [Special.FullAction](Schubert/SpecialTheorem.lean) | Lift actual loops through the covering and read the endpoint plane. The result acts on the original subspaces and on every labeling by $\operatorname{Fin}(d)$. |
| [Divisorial.reduced_branch](Schubert/ReducedBranch.lean) | Actual integral closed subschemes with the required supports, a proper surjection, an isomorphism on a dense open, rationality and explicit birationality to affine space. |
| [Divisorial.geometric_double](Schubert/GeometricDouble.lean) and [Analytic.branch_inputs](Schubert/AnalyticBranch.lean) | A common open containing the generic branch point, with a result over every input field extension and a separate dense family of complex tuples. |
| [Special.intersection_number, Special.cycle_integral](Schubert/SpecialDegree.lean) and [Intersection.simple_degree](Schubert/IntersectionSimple.lean) | Product in the integral presentation, generic sheet count and actual degree of the determinantal zero-cycle. The general branch computation retains the double point. |

## Proof of the global statements

### Dominance, finite open and dimension

The source $Z$ also records lines $\ell_i\subset H\cap K_i$. The marked projection $f\colon Z\to B$ is proper. [CyclicMarks](Schubert/CyclicMarks.lean) assigns the $km$ constraints to $m$ labels in a cyclic order. No block repeats a label, and every label occurs at $k$ marks. Vandermonde independence makes each corresponding square system invertible. [Witness](Schubert/Witness.lean) supplies genuine full frames and a bijective differential. [WitnessEtale](Schubert/WitnessEtale.lean) turns the lifting result into a nonempty étale open in $Z$.

An étale neighborhood of one lift does not control the other lifts. [PrimitiveFiber](Schubert/PrimitiveFiber.lean) uses primitive polynomial relations for individual source coordinates. Their coefficients cannot all vanish under specialization to a principal relation ideal. Finitely many row and column choices account for the entire geometric marked fiber. [GlobalFiniteness](Schubert/GlobalFiniteness.lean) proves dominance, surjectivity and $\operatorname{codim}(B\setminus B^f)\ge 2$. [FiniteEtaleOpen](Schubert/FiniteEtaleOpen.lean) uses properness to get a dense open in the target on which the whole cover is finite étale.

[SmoothIncidence](Schubert/SmoothIncidence.lean) treats the full marked scheme, including intersections of dimension greater than one. [BaseCharts](Schubert/BaseCharts.lean) supplies a polynomial chart through every input. [DimensionScheme](Schubert/DimensionScheme.lean) proves dimension from transcendence degree for integral schemes locally of finite type over a field. It uses Noether normalization on all nonempty affine opens, transports the local rings, and respects the structural field maps. [DimensionProblem](Schubert/DimensionProblem.lean) gives $\dim B=\dim Z=\sum_i h_i(k+m-h_i)$. The two reduced divisors have dimension one less, also checked from their function fields.

### From frame primes to the actual branch

Each critical point over $B^f$ is a specialization of a height-one point described by the frame determinant. The specialization takes place via a family in the marked scheme. Membership of the generalization in the finite open supplies the finiteness assumptions in the older local calculation. Comparing graph pivots and arbitrary competing planes gives uniqueness. [GenericBranch](Schubert/GenericBranch.lean) uses the residue fields of the original points. A free parameter is deleted **after** normalizing the frames, so rationality descends to the actual input divisor.

The separate existence argument in [FoldExistence](Schubert/FoldExistence.lean) constructs a fold with a second-order obstruction in the interior numerical range. Only its generalization must lie in the finite open. [BranchClassification](Schubert/BranchClassification.lean) gives the degree dichotomy and computes, on the original local rings, $\mathfrak m_b\mathcal O_{Z,x}=\mathfrak m_x^2$ at the generic ramification point. [ReducedBranch](Schubert/ReducedBranch.lean) uses the scheme-theoretic images of the residue fields. [ClosedDouble](Schubert/ClosedDouble.lean) gives the actual drop by one in the geometric point count on a common open.

### The topological action

The analytic proof constructs loops. The auxiliary coordinate space uses frames algebraically independent over a countable field. [PairLoops](Schubert/PairLoops.lean) and [PairSymmetry](Schubert/PairSymmetry.lean) join ordered pairs of distinct lifts by interpolation with countably many excluded parameter values. This gives double transitivity. [AnalyticSwap](Schubert/AnalyticSwap.lean) uses a quadratic arc and an antipodal path to exchange two lifts. The other $d-2$ lifts come back separately by ordinary inverse neighborhoods. Conjugating this swap by the ordered-pair action supplies every transposition. Mere transitivity with one swap would leave a gap.

[AnalyticUnframed](Schubert/AnalyticUnframed.lean) projects these loops continuously and identifies a complete fiber, with its lifted endpoints. [TopologicalMonodromy](Schubert/TopologicalMonodromy.lean) moves the result to every transverse basepoint. The closed-point and unmarked comparisons ensure that the action is on the solutions in the question. [AlgebraicMonodromy](Schubert/AlgebraicMonodromy.lean) gives a separate characteristic-zero theorem for automorphisms over the generic input field. The topological assertion does not require a Galois-to-topology comparison assumption.

### Three computations of the degree

**Counting geometric sheets.** Work with ordered marked columns, up to independent nonzero column scalings. Rescale matrix entries by powers of a parameter so that in each rescaled minor its antidiagonal term survives at zero. The allowed limiting supports correspond bijectively to sequences of horizontal strips of lengths $a_i$ filling the $k\times m$ rectangle. A leading-term constraint alone would give no lifting or exhaustiveness statement. The argument proves local uniqueness via a selected system of normalized minors and local existence via a separate rank parametrization. Both systems have invertible first derivatives at the limit. Compactness of unit column representatives excludes additional solutions, including sequences for which a proposed normalization could escape. [StaircaseDegree](Schubert/StaircaseDegree.lean) takes the resulting bijection modulo scalars. [Pieri.geometric_degree](Schubert/PieriGeometric.lean) removes the choices of index sets and identifies the generic geometric count in characteristic zero with the Pieri path count.

**The integral Schubert presentation.** Write $x_1,\dots,x_k$ for the dual tautological roots and $h_j$ for the complete homogeneous polynomials in them. The class $\sigma_j$ is represented by $h_j$. The ring used by the theorem is
$$
\mathcal G_{k,m}=\mathbb Z[x_1,\ldots,x_k]^{S_k}/(h_{m+1},\ldots,h_{m+k}).
$$
[PresentationFinite](Schubert/PresentationFinite.lean) proves that these relations kill all $h_j$ for $j>m$. Lean proves the inverse Chern polynomial identity, the Schur determinant identities, and multiplication by a special class. In [AlternantIntegral](Schubert/AlternantIntegral.lean) the signed coefficient in the product with the Vandermonde determinant equals the number of horizontal-strip chains. [PresentationIntegral](Schubert/PresentationIntegral.lean) proves descent to the quotient on all multiples of all relations. [PresentationBasis](Schubert/PresentationBasis.lean) and [PresentationPerfect](Schubert/PresentationPerfect.lean) prove an integral basis, coefficient extraction and perfect duality by rectangle complementation. Integration extracts the coefficient of the rectangle. Its class equals $\sigma_m^k$ and has integral one. In particular the top product is **uniquely** $d$ times that class. The conversion from a signed integer to a natural number is justified by a proof of nonnegativity.

**Actual intersections.** [IntersectionScheme](Schubert/IntersectionScheme.lean) realizes the scheme-theoretic fiber over $B^f$ as a closed subscheme of the Grassmannian over the input field and tests all determinantal equations on local rings. On a transverse fiber all local lengths are one. [CycleWeights](Schubert/CycleWeights.lean) and [CycleRamified](Schubert/CycleRamified.lean) compute the fundamental zero-cycle degree on a finite fiber with one length-two point. Here every residue degree is one over the algebraically closed input field. [Special.direct](Schubert/SpecialDirect.lean) records equality with the integral on every transverse input and on a common dense open part of the branch. This distinction matters because discarding nilpotents would give $d-1$ on the branch.

**Classical identification and scope.** For the interpretation of the displayed ring as ordinary integral Grassmannian cohomology, see [Grinberg, §2 after Theorem 2.7, p. 6](https://arxiv.org/pdf/1910.00207#page=6), with $n=k+m$ and the deformation parameters zero. [Buch, Notes on Grassmannians, §3, Theorem 3.9 and the preceding paragraph](https://sites.math.rutgers.edu/~asbuch/notes/grass.pdf#page=9) specifies the meeting condition and the convention $\sigma_j=c_j(\mathcal Q)$. The proofs in this project construct the explicit presentation and evaluate the intersection number there. They do not formalize a comparison isomorphism to a separately constructed singular cohomology ring or a Chow ring defined by rational equivalence. No such comparison enters as a Lean axiom. As a further check, [Special.chern_degree](Schubert/SpecialChern.lean) gives the same integer in **any** commutative ring with the finite Whitney identities of the two bundles, the rank bound for $\mathcal Q$ and a linear evaluation taking $c_m(\mathcal Q)^k$ to one. The explicit presentation itself satisfies these identities.

## Earlier foundations and local calculations

### Local notation and theorem index

Work on $Gr(k,k+m)$. For $1\le a_i\le m$ with $\sum a_i=km$, require a solution $H$ to meet each input $K_i$ of dimension $1+m-a_i$ nontrivially. Mark a line in each intersection. We study the map forgetting the solution and marks. Write $F$ for the base field and $K$ for a divisor function field. The Lean files use `k` for $F$ and index sets `α` and `β` of cardinalities $k$ and $m$.

| Where to look | What Lean proves |
|---|---|
| [Atlas.grassmannian_representable](Schubert/Representability.lean) | Over a commutative base ring, a finitely generated module has a scheme representing its constant-rank locally free quotient functor on affine tests. |
| [Atlas.projection, finite_open, unmarked and ramification](Schubert/AtlasIncidence.lean) | The following scheme results specialized to the constructed Grassmannians. Only the ramification statement requires a qualifying framed generic divisor point. |
| [Global.incidenceMorphism](Schubert/GlobalProjection.lean) and [Global.incidenceIdeal_map](Schubert/IncidenceIdeal.lean) | The marked projection is natural on all commutative rings. The incidence ideal commutes with arbitrary change of rings. |
| [GrassModels.model](Schubert/ClosedIncidence.lean) and [GrassModels.proj_eq](Schubert/GlobalTheorem.lean) | From single Grassmannians construct the input product, closed incidence scheme, and projection. |
| [GrassModels.finite_open_comparison](Schubert/GlobalTheorem.lean) | The projection is proper. Its largest finite open commutes with arbitrary base change and satisfies the geometric criterion below. |
| [GrassModels.unmarked_comparison](Schubert/UnmarkedScheme.lean) | Over that open, forgetting marks is a closed immersion representing the unmarked determinant conditions on arbitrary schemes. |
| [Model.scheme_pullback](Schubert/BasedScheme.lean) and [GrassModels.ramification_on_finite_open](Schubert/GlobalTheorem.lean) | The projection on based tests agrees with the order-two local map. A qualifying framed generic divisor point over the open yields exact order two and one critical solution after every field extension. |
| [Framed.divisorBounds](Schubert/Framed.lean) and [Slice.divisorBounds](Schubert/SliceTests.lean) | Both rank estimates at a height-one generic point, before imposing finiteness. |
| [Chart.ramification_divisor](Schubert/Divisor.lean) | For fixed pivots and infinite base field, at most one height-one determinant prime whose generic inputs have finitely many solution planes over its function field. It has multiplicity one and rational function field. The block has corank one, the marks span and the relation has full support. |
| [FrameMap.Survives](Schubert/MovingPrime.lean) | Exact hypotheses in the moving-frame chart. They include nonzero marks, full equation ranks, a generic height-one source prime containing the determinant, finiteness of unmarked solution planes over $K$ and finiteness of the framed fiber over $\bar K$. |
| [FrameMap.ramification_divisor](Schubert/Ramification.lean) | In characteristic zero under `Survives`, the target coordinates have a height-one prime and generate the same rational function field. Exactly one framed lift ramifies over the geometric generic target in this chart. A branch generator pulls back with order exactly two. |
| [Survives.unique_prime](Schubert/MovingPrime.lean) and [Survives.exactly_one](Schubert/Ramification.lean) | The source prime agrees with a fixed parametrization kernel. The uniqueness of the ramified lift holds after every extension of $K$. Neither result asserts existence of a surviving prime. |
| [Descent.ramification_descent](Schubert/DescentTheorem.lean) and [Descent.Ramification](Schubert/LocalDescent.lean) | Over the divisor field, the local pullback represents forgetting the solution plane on all based local test algebras. It pulls back a first-order equation to a unit times a square of exact order two in the maximal ideal. |
| [Intrinsic.one_critical](Schubert/GrassCritical.lean) and [Intrinsic.all_lines](Schubert/AllLines.lean) | Under the same hypotheses every field extension has exactly one solution where the compatible-velocity projection fails to be onto. Every solution has line intersections, including those outside the original graph chart. |

## Grassmannian representability

### What the theorem says

Let $R$ be a commutative ring, $M$ a finitely generated $R$-module, and $n\ge 0$. There exists a scheme $\pi:X\to\operatorname{Spec}R$ and a natural isomorphism of functors on commutative $R$-algebras
$$
 \operatorname{Hom}_{\operatorname{Spec}R}(\operatorname{Spec}A,X)
 \ \simeq\
 \left\{P\subseteq A\otimes_R M:
 \frac{A\otimes_R M}{P}\ \text{is finite projective of constant rank } n
 \right\}.
$$
Here $P$ runs over $A$-submodules. The right side is Mathlib's Module.Grassmannian.functor. [Representability](Schubert/Representability.lean) proves the natural isomorphism with this very functor. [RelativeGrass](Schubert/RelativeGrass.lean) defines the left side as the Yoneda functor of a scheme over the base, restricted to affine tests. The ring, module and test algebras are in one arbitrary Lean universe. The scheme may need many affine charts.

For our incidence problem we use the split ambient module $V_A=A^\alpha\oplus A^\beta$ with $N=|\alpha|+|\beta|$. [AtlasGrassmannian](Schubert/AtlasGrassmannian.lean) supplies the actual scheme Grass, the equivalence grassPoints, and its naturality on all commutative rings. Thus the input called GrassModels earlier in the program is now constructed. The quotient rank $n$ corresponds to **subspace** dimension $N-n$ over a field.

This is a formalization of standard geometry. For the classical free case see [The Stacks Project, §27.22, Lemma 27.22.1](https://stacks.math.columbia.edu/tag/089R). The project uses the Grassmannian definition in the pinned Mathlib revision. The construction and proofs live in this project.

### Why a single affine chart is insufficient

A point $P$ comes with a quotient $Q=V_A/P$ that can be locally free without being globally free. Even for a free quotient, no one subset of the original generators need be a basis. For example the row $(2,3)$ maps $(\mathbb Z/1800)^2$ onto $\mathbb Z/1800$, and neither entry is a unit. Choosing only one coordinate chart would miss this family.

1. **Charts.** For an ordered pivot list $p:\{1,\ldots,n\}\to\alpha\sqcup\beta$, use the open where the images of $e_{p(1)},\ldots,e_{p(n)}$ span $Q$. [PivotBasis](Schubert/PivotBasis.lean) proves that they then form a basis. [PivotOpen](Schubert/PivotOpen.lean) detects this open after arbitrary ring change by the unit ideal condition for full minors of the pivot vectors together with the kernel. Residue-field bases show that these opens cover.
2. **Coordinates.** Normalize the quotient to a matrix $X_p$ with $X_p[:,p]=I_n$. The kernel is a graph. Its vectors with nonpivot coordinate $x$ have pivot coordinate $-X_p[:,p^c]x$. [AffineChart](Schubert/AffineChart.lean) proves the universal property of the chart ring. For injective $p$, [PivotPolynomial](Schubert/PivotPolynomial.lean) identifies it with a polynomial ring over $\mathbb Z$ in $n(N-n)$ variables. Repeated columns force the zero ring. [AffineTransitionBoundary](Schubert/AffineTransitionBoundary.lean) handles ranks zero, $N$, and above $N$, as well as the zero test ring.
3. **Changes of pivot.** Let $B_{pq}=X_p[:,q]$. On the overlap one has
$$
 U_p\cap U_q = D(\det B_{pq})\subset U_p,\qquad
 X_q=B_{pq}^{-1}X_p,\qquad
 B_{pq}B_{qr}=B_{pr}.
$$
   [AffineTransition](Schubert/AffineTransition.lean) proves the identities over rings, including the adjugate version with denominators cleared. [AtlasGluing](Schubert/AtlasGluing.lean) constructs scheme maps from equality of the underlying families, proves the triple-overlap cocycle, and uses scheme gluing. [AffineTransitionScheme](Schubert/AffineTransitionScheme.lean) identifies **those same maps** and opens with the matrix calculation.
4. **Descent.** On a finite principal cover $D(f_i)$ with compatible local submodules $P_i$, take $P$ to consist of the vectors whose image belongs to every $P_i$. Clearing denominators and taking a common power proves $P_{f_i}=P_i$ in [PlaneGluePatch](Schubert/PlaneGluePatch.lean). [PlaneGlue](Schubert/PlaneGlue.lean) descends finite presentation of the quotient, then projectivity and constant rank. [AtlasPoints](Schubert/AtlasPoints.lean) glues in both directions, using finite principal refinements and checking all affine maps on overlaps. In particular the point equivalence holds on nonlocal and nonreduced rings.
5. **General finite modules.** Choose a finite free surjection $F\to M$ with kernel $L$. [QuotientPoints](Schubert/QuotientPoints.lean) identifies quotients of $A\otimes_R M$ with quotients of $A\otimes_R F$ killing the image of $L$. Right exactness gives this even for nonflat base changes. [RelationIdeal](Schubert/RelationIdeal.lean) proves equality of the defining ideals under arbitrary scalar extension by testing both quotient maps. These relations cut out a closed subscheme of the free Grassmannian over the base. The proof uses finite generation of $M$ and permits infinitely many relations.

### Independent checks of the atlas

[checks/atlas.py](checks/atlas.py) is a separate calculation using integer and rational arithmetic.

* For the row $(2,3)$ above, the two charts over $\mathbb Z/225$ and $\mathbb Z/200$ give the same line over $\mathbb Z/25$. Enumeration of 3,240,000 pairs recovers the full kernel of size 1,800. Perturbing a chart by a nonzero square-zero element on the overlap preserves agreement over every residue field there, yet leaves just 360 candidate vectors and recovers neither chart.
* In $R=\mathbb Z[s]/(s^2+5)$, the ideal $I=(2,1+s)$ is a projective rank-one quotient of $R^2$. A section sends $z$ to $(-z,(1-s)z/2)$. The ideal has index two and cannot be principal, since $a^2+5b^2=2$ has no integral solution. On $D(2)$ and $D(3)$ the normalized rows are $(1,(1+s)/2)$ and $((1-s)/3,1)$. Their pivot ratios are reciprocal on $D(6)$. After base change modulo 30, all 810,000 pairs were tested. The charts recover the 900-vector kernel for $I/30I$. Composing with the map into $R/30R$ would instead give a kernel of size 1,800.
* Over $\mathbb Z/4$, all 256 normalized two-row matrices with first block the identity in ambient rank four were tested. Of the 13,440 valid ordered triples of charts, 7,440 detect reversal of matrix multiplication. The test also rejects 656 nonunit pivot choices of determinant two.
* For $M=\mathbb Z/4\oplus\mathbb Z/2$ the script enumerates rank-one quotients over $\mathbb Z/2^j$ for $1\le j\le4$ using two different presentations. Both give the counts $3,2,0,0$. Replacing the relation ideal $(4)$ by its radical $(2)$ would lose both lifts over $\mathbb Z/4$.

## The global incidence map and the marked finite open

Put $N=k+m$ and $h_i=1+m-a_i$. The code indexes each Grassmannian by the rank of its **quotient**. Thus the inputs have quotient ranks $c_i=N-h_i$, the solution has quotient rank $m$, and the lines have quotient rank $N-1$. Write
$$
 B=\prod_i\operatorname{Gr}(h_i,V),\qquad
 Z=\{((P_i),H,(\ell_i)) : \ell_i\subset H,\ \ell_i\subset P_i\},\qquad
 f:Z\longrightarrow B .
$$
Here $V$ denotes the split ambient module with $N$ coordinates. The global scheme construction is absolute over the integers. One can base change to the field in the manuscript. A height-one point in the relative geometry must be interpreted after this base change.

### Construction and assumptions

1. [GlobalPlane](Schubert/GlobalPlane.lean) sends each submodule to the span of its image after extension of scalars. Right exactness identifies the quotient with the tensor product of the original quotient. This handles nonflat maps. Requiring each of the **two containments** separately avoids assuming that intersection commutes with scalar extension. Lines may be nontrivial line bundles.
2. [IncidenceIdeal](Schubert/IncidenceIdeal.lean) identifies the marked tuples with the zero scheme of a functorial ideal. Mapping to quotient rings in both directions proves equality of ideals after base change. [ClosedRule](Schubert/ClosedRule.lean) turns such a rule into a closed subscheme on arbitrary ambient schemes. [AffineYoneda](Schubert/AffineYoneda.lean) proves that natural operations on affine points give unique scheme maps.
3. [GrassModels](Schubert/RepresentProducts.lean) packages the scheme and natural affine-point equivalence for each quotient rank. [Atlas.grassModels](Schubert/AtlasGrassmannian.lean) supplies it. The general statements taking this structure as a parameter continue to apply to any model satisfying that interface.
4. The scheme map comes with a proof of [properness](Schubert/ModelOpen.lean). [ModelCompact](Schubert/ModelCompact.lean) assembles lifts over products of residue fields for quasi-compactness. [ModelDiagonal](Schubert/ModelDiagonal.lean) uses equality ideals for separation. [TotalDescent](Schubert/TotalDescent.lean) and [ModelType](Schubert/ModelType.lean) descend the data to finitely generated subrings for local finite type. [ValuationIncidence](Schubert/ValuationIncidence.lean) contracts the field subspaces to valuation rings and proves uniqueness. These give Mathlib's valuative criterion.

### Exactly which open?

Assume finitely many conditions and $N>0$. For any field-valued input $P$ let $\mathcal S_{\bar K}(P)$ denote **all** geometric solution planes. Then
$$
 P\in B^f \quad\Longleftrightarrow\quad
 |\mathcal S_{\bar K}(P)|<\infty
 \quad\text{and}\quad
 \dim(H\cap P_i)=1\quad\text{for every }H\in\mathcal S_{\bar K}(P)\text{ and every }i .
$$
The empty fiber qualifies. [ProperOpen](Schubert/ProperOpen.lean) uses Mathlib's finite-neighborhood theorem and the proper, locally quasi-finite case of Zariski's Main Theorem. For each open $U$ the restriction of $f$ is finite exactly when $U\subseteq B^f$. [GeometricOpen](Schubert/GeometricOpen.lean) passes to geometric points. A higher-dimensional intersection gives a pencil of choices of one mark with everything else fixed. In the other direction, if every intersection is a line then a solution determines all marks. This reasoning applies over the algebraic closure even when the original field is finite.

### The scheme comparison

[UnmarkedScheme](Schubert/UnmarkedScheme.lean) proves that
$$
 j:Z^f\longrightarrow B^f\times\operatorname{Gr}(k,V),\qquad
 ((P_i),H,(\ell_i))\longmapsto ((P_i),H)
$$
is a closed immersion and identifies its image on **every test scheme**. A map $T\to B^f\times\operatorname{Gr}(k,V)$ factors uniquely through $j$ exactly when, after every test $\operatorname{Spec}R\to T$ from a local ring, the following determinant equations hold for each $i$.
$$
 \det(B_1+B_2)=0\quad
 \text{for all } B_1,B_2\in\operatorname{End}_R(V_R)
 \text{ with } B_1 H=0,\quad B_2 P_i=0.
$$
Local test rings may have nilpotents and need no section of their residue map. The formal predicate [Determinantal](Schubert/StackedDet.lean) uses these equations directly.

**Coordinate interpretation, on paper.** The operators $B_1+B_2$ are the composites of $A:V_R\to V_R/H\oplus V_R/P_i$ with arbitrary maps back to $V_R$. In local bases, row selection recovers every full-column minor of $A$. Cauchy–Binet expresses the other determinants in the ideal of those minors. Splitting off the identity block for $V_R/H$ reduces that ideal to the size-$k$ minors of $H\to V_R/P_i$. For special Schubert inputs $c_i=k+a_i-1\ge k$, so these are maximal minors. If the codomain has rank less than $k$, the condition is automatic. This explains the agreement with the conventional equations in the manuscript. The general Cauchy–Binet translation to a separate list of coordinate minors is outside the Lean statement.

**Proof in Lean.** [GlobalIntersection](Schubert/GlobalIntersection.lean) proves over any ring that the marked line equals the full intersection if all field tests have intersection dimension at most one. This proves monicity on the finite open. [ClosedForget](Schubert/ClosedForget.lean) upgrades it to a closed immersion by properness and separation. To test its image one must recover each line from the determinants. Over a local ring a trivial residue kernel would give a unit minor. Thus all residue incidences hold, and the finite-open criterion makes each residue kernel a line. The stacked residual projection $A$ has free target. Add one row detecting its residue kernel and lift a left inverse modulo the maximal ideal. This gives $B,v,\lambda$ with $d=\det(BA+v\lambda)$ a unit. [RankOneDet](Schubert/RankOneDet.lean) produces $x$ with
$$
 Ax=0,\qquad \lambda(x)=d,\qquad
 \lambda(y)x=d y \quad\text{whenever }Ay=0 .
$$
Consequently $x$ is primitive and generates the full kernel. Conversely a primitive kernel vector kills every determinant by the adjugate identity. [LocalClosed](Schubert/LocalClosed.lean) checks the kernel ideals of closed immersions using localizations and glues the unique lifts. The theorem iso_unmarked gives an isomorphism over the ambient product with any closed model having these local equations.

### Connection to the divisor proof

[FiniteDescent](Schubert/FiniteDescent.lean) derives both moving-frame finiteness hypotheses and the rank conditions from injective frames and a single finite **geometric marked** fiber. The argument precedes the divisor calculation. [ModelComparison](Schubert/ModelComparison.lean) replaces this geometric test by membership in $B^f$. The generic height-one hypothesis, Jacobian vanishing, the size and sum conditions, and characteristic zero are still required. [BasedScheme](Schubert/BasedScheme.lean) shows that projection of a based scheme lift induces the very same pullback homomorphism used below. The earlier intrinsic velocity calculation controls competing solutions in every chart.

## Coordinates and the Jacobian

Write $H$ as the graph of $X:F^k\to F^m$. In coordinates over any extension, let $v_i$ generate the mark in the upper space. Set $d_i=m-a_i$. Write $N_i$ for a $d_i\times m$ surjective equation matrix and $B_i=N_i^t$. For a $k\times d_i$ matrix $G_i$ the input is the image of

$$
(c,t)\longmapsto (cv_i+G_it,\ X(cv_i+G_it)+B_it).
$$

[ChartInputs](Schubert/ChartInputs.lean) proves the marked-line intersection and identifies $U_i=\ker N_i$ with the annihilator of the projected input. The normalized chart fixes one coordinate of $v_i$ to one, a pivot minor of $N_i$ to the identity and a row of $G_i$ to zero. [Decode](Schubert/Decode.lean) reads the free coordinates. The prime and every finiteness test concern the same input data.

The [moving-frame map](Schubert/FrameMap.lean) also allows free choices of frame. Its first input column has upper block $W_i=v_i+G_i l_i$ and lower block $XW_i+B_i l_i$. The remaining columns are $(G_i,XG_i+B_i)$. [FrameInputs](Schubert/FrameInputs.lean) checks that their span is the displayed input. The first-order expansion is exact modulo a square-zero parameter. [Differential](Schubert/Differential.lean) uses linear equivalences over a commutative ring to reduce the differential to the identity and the square block

$$
A:(\dot X,(\dot l_i))\longmapsto(\dot Xv_i+B_i\dot l_i)_i .
$$

The equality of dimensions follows from the total weight. The polynomial $J$ is $\det A$ in a chosen ordering. Its left kernel is the space of relations $\sum_i v_i\otimes u_i=0$ with $N_i u_i=0$. In the normalized theorem $J$ is the restriction of this block determinant. The two charts have different coordinate rings.

## Proof of the two dimension estimates

For a tuple $u$, let $S=\{i:u_i\ne0\}$, $p=|S|$ and $r=\operatorname{rank}(v_i)_{i\in S}$. Set $M=(v_i)_{i\in S}$ and stack the active $N_i$ into $N$. Define $\delta(C)=\dim\ker C\cdot\dim\operatorname{coker} C$. Lean proves the stronger simultaneous bound

$$
\delta(M)+\delta(N)\le 1.
$$

At the generic point of a prime divisor the ideal of relations is principal. [Height](Schubert/Height.lean) and [Derivative](Schubert/Derivative.lean) prove that velocities killing its generator's differential extend to field derivations. The argument also works if that differential vanishes. Differentiating $Cx=0$ shows that $\dot Cx$ belongs to the image of $C$. Thus each induced map from kernel to cokernel vanishes on those velocities.

For arbitrary variations the two normal maps are jointly surjective because the entries vary independently. The dimension of their common target is the sum of the two defects. Since their kernel contains the kernel of one scalar functional, [Budget](Schubert/Budget.lean) bounds this sum by one. [Gauge](Schubert/Gauge.lean) and [SliceTests](Schubert/SliceTests.lean) correct velocities at the fixed pivots without changing the normal maps. This handles the normalized chart directly.

[TwoEstimates](Schubert/TwoEstimates.lean) extracts the two fields of `DivisorBounds`.

1. $(k-r)(p-r)\le1$.
2. If $r=k-1$ and $p=k$, the first defect equals one. Hence $N$ has maximal rank and
   $\dim\bigcap_{i\in S} U_i\le\max(0,m-\sum_{i\in S}(m-a_i))$.

## From spanning to a unique prime

A nonzero relation forces $p>r$. If $r<k$, the first estimate leaves only $r=k-1,p=k$. Then all active coefficients are proportional to a common nonzero vector, so the second estimate gives $\sum_{j\notin S}a_j<m$. [Family](Schubert/Family.lean) constructs infinitely many solution planes containing the active hyperplane. This contradicts finiteness and proves [spanning](Schubert/Spanning.lean).

[Motion](Schubert/Motion.lean) varies the equations with the marks fixed. For prescribed $w_i$, choose $\dot N_i u_i=N_i w_i$. Along realizable variations, $w_i+\dot u_i\in U_i$ and $\sum v_i\otimes\dot u_i=0$. Spanning makes the unrestricted tensor sum onto. Again one scalar condition bounds the codimension of the active tensor image by one. That image already has a relation, so omitting any positive-size block is impossible. This proves full support and corank one together.

A left relation and a right kernel vector detect a single free equation entry. Along its coordinate line $J(t)=ct$ with $c\ne0$ at the generic point. [Rational](Schubert/Rational.lean) gives exact multiplicity one and shows that all coordinates except this entry are independent generators of the function field. [Parametrization](Schubert/Parametrization.lean) constructs a common family of relations. Its specialization at every qualifying point and nonzero determinant polynomial in its kernel give [uniqueness](Schubert/UniquePrime.lean) by height one. [NormalizedPrime](Schubert/NormalizedPrime.lean) handles pivot denominators separately.

## From the source divisor to the branch equation

1. **Algebraicity.** [FiniteTarget](Schubert/FiniteTarget.lean) injects embeddings over the input field into the geometric framed fiber. A nonempty transcendence basis would produce infinitely many embeddings by translation. Thus the source divisor field is algebraic over the target entries. [FiniteFrames](Schubert/FiniteFrames.lean) separately proves the required framed finiteness given independent input frames, finitely many geometric solution planes and a one-dimensional intersection at every solution.
2. **Comparing all ramified lifts.** In characteristic zero any derivation fixing the target entries vanishes by [Rigidity](Schubert/Rigidity.lean). It follows that the differential is injective on the source divisor directions. [Extend](Schubert/Extend.lean) extends field derivations to any larger field. The corresponding image velocities also lift through every competing point with the same target. Their span has codimension at most one. Every proper differential image containing it is therefore forced to agree with it. The formal conclusion in [CommonTangent](Schubert/CommonTangent.lean) is the inclusion needed for recovery. It avoids constructing the tangent bundle of the branch locus.
3. **Recovery and the image field.** The rank-one target displacements in [Recovery](Schubert/Recovery.lean) detect every mark. Spanning recovers $X$ and independence of projected columns recovers the rest. [BaseRecovery](Schubert/BaseRecovery.lean) works after field extension. Every embedding over the target preserves ramification, so uniqueness forces every embedding to fix the source coordinates. [Birational](Schubert/Birational.lean) concludes that the target entries generate $K$. [TargetHeight](Schubert/TargetHeight.lean) bounds the target prime's height by one. Dependence gives the opposite inequality.
4. **Exact order.** Let $f$ generate the source prime, $b$ generate the target prime and $\Phi$ be the displayed polynomial forgetful map. Both generators have a nonzero partial derivative at their respective generic points. For $A=b\circ\Phi$, every coordinate derivative of $A$ vanishes modulo $f$ because each image velocity is realized by a derivation of the divisor field. Differentiating $A=fs$ gives $f\mid s$. For the reverse bound choose a target direction $e_j$ with $\partial_j b\ne0$ at the target point. [Adjugate](Schubert/Adjugate.lean) solves $d\Phi(v)=Je_j$ over the polynomial ring. Thus $D_v A=J(\partial_j b)\circ\Phi$ has order exactly one along $f$. A multiple of $f^3$ would have derivative divisible by $f^2$. [OrderTwo](Schubert/OrderTwo.lean) and [Pullback](Schubert/Pullback.lean) combine these facts to prove
   $$
   f^2\mid b\circ\Phi,\qquad f^3\nmid b\circ\Phi.
   $$
   This proves the divisorial index in the frame chart directly. The older conditional local-parameter calculation remains available separately.

## What descends to the Grassmannians

### The local statement

Let $z$ be a moving-frame point satisfying [Survives](Schubert/MovingPrime.lean) in characteristic zero. Write $H_0$ for its solution and $P_{i,0}$ for the images of its input frames over $K$. Consider **any** commutative $K$-algebra $R$ with augmentation $\rho:R\to K$ such that $\rho(r)\ne 0$ implies $r$ is a unit. This is a local ring with residue field $K$. In particular the theorem includes $K[\epsilon]/(\epsilon^j)$ for every $j\ge 1$.

The target consists of subspaces $P_i$ over $R$ reducing to $P_{i,0}$. The source adds a subspace $H$ reducing to $H_0$ and satisfying incidence with every $P_i$. These are [Mathlib Grassmannian points](Schubert/ActualPoints.lean), indexed by the rank of the quotient. Reduction means equality of images under reduction of ambient coordinates. Incidence requires a common vector on which an ambient linear form takes value one. On these lifts it is equivalent to vanishing of the full set of maximal minors of $P_i\to V/H$.

There are local rings $A$ for the input and $B$ for incidence. Their [based ring maps](Schubert/TestPoint.lean) to $R$ preserve scalars and reduce to the prescribed coordinates. Lean proves bijections of these ring maps with the two sets of lifts. [Base change](Schubert/GrassBaseChange.lean) sends submodules to the span of their images. For the ring homomorphism $\pi^*:A\to B$, forgetting $H$ sends the point $\psi:B\to R$ to $\psi\circ\pi^*$. The equality holds for all elements of the local rings, including fractions.

With $\mathfrak m_A,\mathfrak m_B$ the maximal ideals, the [exact conclusion](Schubert/LocalDescent.lean) is
$$
\begin{gathered}
 b\in\mathfrak m_A\setminus\mathfrak m_A^2,\quad
 f\in\mathfrak m_B\setminus\mathfrak m_B^2,\quad u\in B^\times,\\
 \pi^*b=u f^2\in\mathfrak m_B^2\setminus\mathfrak m_B^3,
 \qquad f^3\nmid\pi^*b .
\end{gathered}
$$
[SliceOrder](Schubert/SliceOrder.lean) obtains these functions by restricting the framed equations after extension to $K$. In a singular ring, ruling out divisibility by $f^3$ alone would leave open membership in $\mathfrak m_B^3$. The second-derivative test rules out both. This statement does not assert that $A$ and $B$ are discrete valuation rings, or identify a global discriminant ideal.

### Why no infinitesimal lifts are lost

1. Choose a splitting with first projection $p_i$ satisfying $p_i F_i=1$ at the input frame $F_i$. [GraphLift](Schubert/GraphLift.lean) and [BasedLift](Schubert/BasedLift.lean) prove that arbitrary Grassmannian lifts of the given subspaces automatically have graph coordinates over $R$. Lifts of a residue basis give a section after an invertible matrix correction. Projectivity of the quotient supplies an ambient retraction. A projection $T$ to the remaining kernel reduces to zero, so $1-T$ is invertible and this kernel vanishes.
2. [TailLift](Schubert/TailLift.lean) lifts a left inverse for the tail of the frame projected modulo the solution. [Determinantal](Schubert/Determinantal.lean) tests all maximal minors after row combinations. Inserting the left inverse in the last rows recovers the projected-column equations. [EliminateMark](Schubert/EliminateMark.lean) recovers the unique mark by normalizing its invertible first coefficient. These arguments work with zero divisors.
3. [ChartEquations](Schubert/ChartEquations.lean) proves that the target equations impose exactly $p_i F_i=1$, and that their pullbacks impose this same normalization on the output frames. [LocalPoint](Schubert/LocalPoint.lean) and [RingFrames](Schubert/RingFrames.lean) prove the universal property of the quotient followed by localization. [GrassDescent](Schubert/GrassDescent.lean) identifies the projection in graph coordinates. [DescentTheorem](Schubert/DescentTheorem.lean) removes the coordinates from its pointwise statement.
4. The projection of a frame velocity $Y_i$ onto basis changes is $F_i p_i Y_i$. [Cut](Schubert/Cut.lean) shows that every such velocity lifts, a kernel velocity detects $f$, and a normalized target velocity detects $b$. The same lifting corrects the acceleration of the slice equations. [SecondJet](Schubert/SecondJet.lean) uses the product rule to show that this corrected second derivative kills the equations and every product of three functions vanishing at the point. On $u f^2$ its value is $2u(z)(df(v))^2\ne0$.

### Why the competing planes need no common chart

For $H$ and $P_i$ over a field extension of $K$, write $V$ for the ambient space. A velocity of $H$ is a map $H\to V/H$, and similarly for $P_i$. [Compatibility](Schubert/GrassField.lean) means the velocities agree on $H\cap P_i$ after passage to $V/(H+P_i)$. The tested projection forgets the velocity of $H$.

[PlaneMotion](Schubert/PlaneMotion.lean) realizes field derivations on an arbitrary subspace using a projection onto it. If the compatibility projection fails to be onto, the allowed input-frame motions lie in the distinguished differential image. Rank-one motions built from linear forms vanishing on a competing $H$ are among these. The full-support relation forces every distinguished mark into $H$, and spanning gives equality by [RecoverPlane](Schubert/RecoverPlane.lean).

At higher intersections the full compatibility condition could be stronger than the linearization of the maximal minors. The following separate argument eliminates that concern on the fiber under study. With $r_i=\dim(H\cap P_i)$, surjectivity implies
$$
 \sum_i r_i(a_i+r_i-1)\le km=\sum_i a_i
$$
by [IntersectionRank](Schubert/IntersectionRank.lean). For a meeting solution all $r_i\ge1$, so equality forces $r_i=1$ for every $i$. The unique nonsurjective solution has the same line property by the independent projected columns. [AllLines](Schubert/AllLines.lean) therefore covers the entire fiber. The proof uses the two finiteness assumptions in the original moving-frame hypothesis. The line conclusion cannot be used circularly to supply those assumptions.

## Independent checks

An alternative dimension count for the two estimates is to work with arbitrary matrix entries. On a rank-$r$ minor open, [RankChart](Schubert/RankChart.lean) identifies an eliminated $(k-r)\times(p-r)$ block. A second rank drop in the **independent** stacked matrix imposes at least one further equation. The first defect must therefore be at most one, and when it equals one the second block has maximal rank. This is a consistency check on the first-order argument. The proof in Lean accounts for fixed pivots directly.

[checks/exact.py](checks/exact.py) uses SymPy to differentiate all entries of the framed map, independently of the Lean proof. For four lines in projective three-space the full $32\times32$ Jacobian and the augmented block have determinant $2(z-3)$. Plücker incidence cuts the Klein quadric in a double solution at $z=3$ and two distinct solutions at $z=4$. A locally valid discriminant has target derivative $13824$ and pulls back to $144(z-3)^2(3z-11)^2$. This is a local test at $3$ where the chosen minor is a unit. The script also checks a mixed-weight case and an infinite fiber with a simple determinant zero and nonspanning support. A simple determinant zero alone would be inadequate. These examples are separate from the general proof.

[checks/descent.py](checks/descent.py) instead works directly with the four equations $\det[H,P_i]=0$ on Grassmannian charts. It checks the fiber on all six solution charts, changes the bases and input pivots, and compares the resulting conormal endomorphisms of the ambient space. At $z=3$ the solution Jacobian has rank three and the second derivative divided by the transverse pairing is $-12$ in both choices of coordinates. A second check substitutes $X=tI+t^2A$ in the determinants modulo $t^3$, allowing every matrix $A$. The first-order lift cannot be extended with the four input planes fixed. Varying the fourth input by $I+s t^2 E_{41}$ forces $s=6$, agreeing with the derivative test. At $z=4$ both solutions have rank four. These are finite examples, separate from the proof for arbitrary index sets.

[checks/global_fiber.py](checks/global_fiber.py) directly solves the two kinds of equations over $\mathbb Q$. It checks all six solution charts, then all sixteen normalized line charts over the support, separately for two fibers. For the $z=3$ example both fibers have ring $\mathbb Q[d]/(d^2)$, with a unique lift of all four marks. For the four planes
$$
 \langle e_1,e_2\rangle,\quad \langle e_1,e_3\rangle,\quad
 \langle e_2,e_4\rangle,\quad \langle e_1+e_2,e_3+e_4\rangle
$$
the unmarked fiber has the same double-point ring. The marked fiber is a reduced projective line. Indeed $H=\langle e_1,e_2\rangle$ is the unique geometric solution. The first intersection is two-dimensional, so the first mark can be any line in $H$. On either chart for this mark its incidence kills the nilpotent $d$, and the remaining marks are forced. Thus finiteness of the unmarked fiber alone cannot replace the hypothesis in the theorem. These exact examples are independent of the formal proofs.

The script also enumerates all $4^6=4096$ matrices of shape $3\times 2$ over $\mathbb Z/4$. These can occur as the maps from $H$ to $V/P$ with $H=R^2$ and $P$ the graph of the negative matrix inside $R^2\oplus R^3$. The test computes all primitive kernel lines directly. Of the 4,032 matrices with residue rank at least one, exactly 336 have vanishing two-row minors. Each of these 336 has a unique primitive kernel line equal to its entire kernel. Outside that rank range all 64 matrices have zero minors, and 42 have **no** primitive kernel line. For instance, use rows $(2,0),(0,2),(0,0)$. This checks why the special-fiber line condition in the proof matters.

### Independent control in the four-line problem

Here is an additional check on paper, outside Lean. In the four-line example the determinant has a simple zero on a coordinate line through $z=3$. Factor the full source polynomial over $\mathbb Q$. Exactly one irreducible factor vanishes at this point, and it occurs once, since two vanishing factors would give a double zero on the line. Its principal prime has height one. The same argument works for the normalized coordinates of this example.

At this point all six pairwise determinants of input frames are nonzero. The four linear meeting equations in Plücker coordinates have a nonzero $4\times4$ minor. Using that minor, the restriction of the Klein quadric to their projective line has a nonzero coefficient, since the restriction is a nonzero multiple of $t^2$. These nonvanishings, together with the open mark and row conditions, persist at the generic point of the chosen factor. Indeed every polynomial nonzero at the point is outside its prime. Consequently the geometric fiber of planes is finite even over an algebraic closure. No solution equals an input because every pair of inputs is disjoint in projective space. Every intersection at a solution is therefore exactly a line. The framed finiteness criterion now applies. This checks that the moving-frame hypotheses have a genuine instance, using the elementary description of $Gr(2,4)$ by the Klein quadric.

## Scope of the result

The earlier conditional frame statements remain useful on their original hypotheses. The global proofs above discharge the required conditions for the direct theorem. The pencil theorem additionally controls every branch value of each pencil in a suitable open. Special pencils can have a double fiber at a crossing of two sections, as [the exact pencil check](checks/pencil.py) illustrates.

The independent tests are controls for the proofs. They include full Jacobians and singular variants, local rings with nilpotents, rational and finite-field incidence, simultaneous pairs, fold arcs, leading minors, exact Pieri counts and complement duality. In the unmarked first-order check, tests at larger intersections distinguish the vanishing of determinant derivatives from lifting an entire intersection. The latter condition would give an incorrect tangent test. See the [pencil verification record](verification-history/verification-pencil.txt) for commands, counts and SHA-256 hashes at that stage.

## Reproduce the Schubert library checks

Use the toolchain in [lean-toolchain](lean-toolchain) and the pinned mathlib revision in [lake-manifest.json](lake-manifest.json). From a fresh clone, with Elan and Git available, fetch the cache and run [VerifyPencil.ps1](VerifyPencil.ps1) in PowerShell.

```text
lake exe cache get
./VerifyPencil.ps1
```

The Lean checks may also be run separately.

```text
lake build
lake env lean Guide.lean
lake env lean Audit.lean
lake env lean --run checks/ReplayProject.lean
```

[Audit.lean](Audit.lean) reports the transitive axiom dependencies of 1,036 named declarations, including the main statements. The script accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checks proof terms. The independent statement audit traced the definitions back to the mathematical objects separately. [verification-pencil.txt](verification-history/verification-pencil.txt) records the pencil run. [verification-symmetric.txt](verification-history/verification-symmetric.txt) and [verification.txt](verification-history/verification.txt) are preserved records of the two earlier source snapshots.

[ReplayProject.lean](checks/ReplayProject.lean) uses Lean's kernel replay routine with one environment initialized from external imports. It rejects a starting environment that already imports any Schubert module, then checks the project in dependency order. For an additional per-file check, [ReplayPencils.lean](checks/ReplayPencils.lean) calls the toolchain's own `replayFromImports` function sequentially on the 96 new modules. Run the two commands below one after the other.

```text
lake env lean checks/ReplayPencils.lean
lake env leanchecker --verbose Schubert.UnmarkedJacobianRegular
```

An alternative, `./VerifyPencil.ps1 -CheckFiles`, passes each requested module name to the checker CLI. That route can take longer because the checker scans the entire search path for each name. The original [Verify.ps1](Verify.ps1) performs per-module replay over the entire project and is substantially slower. Avoid running two concurrent copies on a memory-limited system.

For the later genus and comparison theorems, use the [genus guide](GENUS.md) and run `./VerifyGenus.ps1 -Controls` from the root. This also replays the seven modules under the `Gap` import. The [current verification record](verification-genus.txt) lists the independent checks, including the optional larger tests.
