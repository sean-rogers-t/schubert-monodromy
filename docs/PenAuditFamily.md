# Pencil family and flag audit

Reviewed 21 December 2026. I found no unresolved mathematical gap in the 27 files in `PenSimple*`, `PenRoots*`, `PenFamily`, `PenTopo*`, `PenFlag*` and `PenMember*`. I traced their use through the restrictions to actual geometric inputs and solutions. I also reviewed the local monodromy and degree-one conclusions in `PenSwapChart` and `PenInertia`. Two distinctions matter for the statement. The polynomial punctures can include transverse members. The flag open uses all adapted representatives, with a separate analytic topology on the members of each pencil.

## Elimination and critical points

[PenSimpleGeneric](../Schubert/PenSimpleGeneric.lean) chooses a derivation for each initial coordinate while fixing the direction coordinates. In characteristic zero their linear combination gives a prescribed derivative of the initial tuple. Differentiating the lift equation gives
$$
D\mathrm{forget}_z(\partial z)=u+(\partial t)V.
$$
The unrestricted scalar $t$ can depend on the coefficients. Its derivative is retained. If the velocity $V$ lifts, subtracting that lift times $\partial t$ gives surjectivity. [PenSimpleTests](../Schubert/PenSimpleTests.lean) uses the given square index bijection to equate invertibility with a nonzero determinant. [PenSimpleDual](../Schubert/PenSimpleDual.lean) separately tests failure of augmented surjectivity by a functional annihilating every column and the velocity. Pairing with an auxiliary vector to give one excludes the zero functional. This test needs no square assumption.

[PenAvoid.eliminate](../Schubert/PenAvoid.lean) quantifies over field extensions. If the ideal of all failure equations missed the multiplicative set of renamed nonzero parameter polynomials, a prime over that ideal could still avoid the set. The fraction field of its quotient would give a counterexample with independent parameters. Consequently a renamed nonzero polynomial lies in the ideal. This certifies exclusion for **all** values of the eliminated variables, including every finite pencil parameter and every lift, on a single principal open. The reasoning works over ℂ by using larger extension fields at the generic point.

The chart test alone gives implications conditional on a lift. [PenAvoidDifferential](../Schubert/PenAvoidDifferential.lean) takes finite products over target permutations, and [PenAvoidChart](../Schubert/PenAvoidChart.lean) obtains a presentation of the chosen critical solution by row and column permutations. The permutation acts on the velocity as well as the point. [PenAvoidBranch](../Schubert/PenAvoidBranch.lean) separately ensures the finite locus, a single nonregular solution, and line intersections at every nontransverse finite member. Infinity is transverse there. Other solutions can use their own charts. The order-two assertion on the restricted analytic curve requires a further local argument beyond these tests.

## Punctures and transport

[PenRootsAlgebra](../Schubert/PenRootsAlgebra.lean) removes repeated factors over the fraction field. After clearing denominators, both divisibilities $q\mid p$ and $p\mid q^n$ hold up to scalar multipliers. The exceptional product includes both multipliers, the factor from the Bézout identity for $q,q'$, and the leading coefficient of $q$. Specialization therefore preserves the zero set and separability of the replacement, with constant degree. Degree zero gives the empty labeling set. The [inverse function argument](../Schubert/PenRootsInverse.lean) continues simple roots of the replacement. [PenRoots](../Schubert/PenRoots.lean) uses the degree count at nearby parameters to rule out additional roots.

[PenFamily](../Schubert/PenFamily.lean) keeps the parameter open and the transverse certificate rational. The factor $p(x)$ keeps the zero section and prevents identically vanishing restrictions. Interpolating both the coefficients and the scalar gives a univariate product nonzero at both endpoints, hence a path in the total space. The labels are local and can change names on overlaps.

[PenTopoMotion](../Schubert/PenTopoMotion.lean) bounds the Lipschitz constant of the correction by the sum of displacements divided by the cutoff radius. Shrinking makes this less than one, so the motion is injective and cannot send an allowed point into a moving puncture. [PenTopoLocal](../Schubert/PenTopoLocal.lean) contracts the projected loop in a convex ball within the open and fixes endpoints by the identity motion on the diagonal. [PenTopo](../Schubert/PenTopo.lean) adds the moving base point as a distinct label and composes finitely many local motions on a subdivision. The resulting homotopy has exactly the specified trace, which suffices for conjugacy. This argument uses neither global root labels nor surjectivity of the motion on the plane.

## Flags and the full transverse pencil

Write $r=m-a_i$. [PenFlagRank](../Schubert/PenFlagRank.lean) uses one upper row and $r+1$ lower rows for the moving extended frame. These exist since $k>0$ and $1\le a_i\le m$. Distinct coefficient variables give a nonzero minor. [PenFlagInterval](../Schubert/PenFlagInterval.lean) identifies every strict intermediate space with one direction $(t,1)$ or $(1,0)$ modulo the common tail. For a maximal condition the tail is zero and the extended frame has two columns. There is no omitted line or duplicated endpoint.

[OpenFlags](../Schubert/PenFlagData.lean) is quotient Zariski openness on geometric flags and all fixed planes. [PenFlagRepresent](../Schubert/PenFlagRepresent.lean) proves surjectivity. [PenFlagChange](../Schubert/PenFlagChange.lean) changes bases uniformly while preserving the tail and matching unused coefficients by translation in the kernel. Thus [PenFlagOpen](../Schubert/PenFlagOpen.lean) proves that a flag with one good representative has a principal neighborhood at **every** representative. The nonemptiness and intersection arguments use products of nonzero polynomials over an infinite field.

[PenMemberBasic](../Schubert/PenMemberBasic.lean) identifies all geometric members including infinity. [PenMember](../Schubert/PenMember.lean) connects the certified origin to any transverse endpoint. The interpolation keeps the tail and other inputs fixed. The path can avoid every certificate zero except the endpoint scalar, where the endpoint itself supplies transversality. The topology comes from the actual Grassmannian product throughout. [PenParam.homeomorph](../Schubert/PenParam.lean) additionally identifies the full geometric pencil with `OnePoint ℂ` via the reciprocal chart at infinity. [PenRestrict](../Schubert/PenRestrict.lean) and [PenActual](../Schubert/PenActual.lean) pass the permutations of certified loops to the restriction over the entire transverse pencil via an explicit fiber equivalence.

The additional [PenBad.open_bad](../Schubert/PenBad.lean) bounds the actual nontransverse affine set by the finite labels. If it were empty, the map of certified parameters would extend over ℂ, making every such loop act trivially. [PenVertical.on_each_line](../Schubert/PenVertical.lean) then forces the fiber to have at most one element. Thus degree greater than one guarantees an actual bad member. In degree one the singleton action is full and the ambient branch set in the finite locus is empty by `Divisorial.degree_classification`.

## Comparison with scheme opens

The following supplementary results are part of the implementation. [PenZariski.openFlags_iff](../Schubert/PenZariski.lean) equates the adapted-frame criterion with polynomial openness on the full product of independent frame matrices, restricted only by full rank and inclusion of the two ranges. Each representative is tested in every finite linear coordinate system on this product. One implication duplicates the tail matrix. For the other, [PenZariskiComplement](../Schubert/PenZariskiComplement.lean) chooses complementary columns by fixed linear combinations near the given point. A determinant keeps them independent together with the lower columns. The dimension equality then recovers the upper plane. This also works for zero lower columns.

[PenScheme.scheme_open](../Schubert/PenScheme.lean) proves the following direction over any field $K$ with the stated finite index types. If `OpenFlags U`, there exists an open $V$ of the product of Grassmannian schemes over $K$ such that
$$
U=\{P\mid \operatorname{point}(P)\in V\}.
$$
The ambient product is $\operatorname{Spec}K$ times the target of the atlas incidence model for the quotient ranks of the two bounds and the fixed planes. The map `point` evaluates the section specified by those very planes at the unique point of $\operatorname{Spec}K$. The equality is exact on all flags. In particular nonemptiness of $U$ gives a flag in the intersection with the ambient open.

The proof uses the [affine lifting of frame columns](../Schubert/PenSchemeColumns.lean). In an affine neighborhood with coordinate ring $R$ and a $K$-point, each basis vector in the specialized subspace lifts to a vector of the corresponding universal submodule. Here the map $R\to K$ retracts the structure map, allowing coefficients in linear combinations to lift. A product of nonzero determinants keeps these frames independent after specialization. [PenSchemeFamily](../Schubert/PenSchemeFamily.lean) pulls the matrix test back to one regular function there. [PenSchemeAffine](../Schubert/PenSchemeAffine.lean) takes the union of the resulting basic neighborhoods in the ambient scheme.

The statement concerns restrictions to rational flags. It does not construct a separate flag subscheme, assert the reverse implication from all scheme opens to `OpenFlags`, or identify every ambient point as a flag. The matrix criterion is an equivalence. The scheme result supplies the ambient open required for the one-input theorem. The finite determinant tests and the matrix proof of density remain available independently.

## Local inertia and degree one

[PenSwapChart.local_swap](../Schubert/PenSwapChart.lean) starts with one square chart, ordinary local homeomorphisms at all other points over the center, and a finite special fiber of size $d-1$. Removing the square-chart center leaves exactly $d-2$ points. [AnalyticSections.local_sections](../Schubert/AnalyticSections.lean) separates them in the Hausdorff source and provides distinct continuous sections on a common neighborhood. When $d=2$, this section family is empty and the argument still works.

Write the local equation as $\pi(f(s))=g(s^2)$. Intersect the requested neighborhood with the domain of the ordinary sections and the complement of the other exceptional values. Finiteness of the exceptional set and the $T_1$ property make this a neighborhood of the center. [AnalyticArc.small_antipodes](../Schubert/AnalyticArc.lean) gives a path between opposite nonzero parameters that stays over this intersection and avoids zero. Injectivity of $g$ excludes the special value along the path. The image is a loop because the squares coincide, and the distinguished lift has different endpoints by injectivity of $f$. [PenArc.swap_of_lift_near](../Schubert/PenArc.lean) uses the lifting property of the specified cover. The other $d-2$ sections each close up, so exactly two sheets move.

[PenInertia](../Schubert/PenInertia.lean) uses the ordinary fiber counts from `FullMonodromy` and the actual special fiber equivalence `allSolutions`. The cover is precisely the restriction of the unmarked incidence. The argument uses no global surjectivity of monodromy. It proves that every neighborhood of every branch value contains a loop in the ordinary base acting as a transposition. The base point may depend on the neighborhood. The theorem does not prescribe a winding number or select a particular generator. In degree one the exceptional set is empty by `nonempty_iff`, all original fibers are singletons, and the continuous proper bijection is a homeomorphism. I found no missing assumption in either conclusion.

## Independent Lean checks

A direct scratch import compiled 71 declaration checks and five extra test theorems. Each `#print axioms` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The scratch file was removed after checking. Integrated compilation and project-wide replay are separate checks.

| Test | Checked result |
| --- | --- |
| $k=m=1$, one maximal condition | Every flag equals the unique pair $(0,V)$, with no other fixed input. The entire flag space satisfies `Symmetric P 1`. |
| $k=3,m=2$, weights $(2,1,1,1,1)$, first input moving | Intersecting the two opens gives adapted coefficients, an actual nontransverse finite member satisfying `SimpleInput`, and transverse infinity. |
| Empty set of moving slots | For any nonzero certificate the chosen family allows every scalar. |
| No moving direction in the square differential test | All lifts on a suitable principal open have invertible differential, over every extension of ℚ. |
| Constant family of polynomials $t^3$ | The local enumeration contains exactly one distinct root despite multiplicity three. |

Separate fresh imports after the matrix and scheme additions checked both comparison results and their application to `OneInput.symmetric`. Each dependency report again contained only `propext`, `Classical.choice` and `Quot.sound`. The local inertia review above was by inspection of the source and the statements used in its proofs.
