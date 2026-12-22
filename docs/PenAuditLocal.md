# Independent review of the local pencil argument

Reviewed 21 December 2026. At each nontransverse member covered by `BranchControl`, the unique critical **solution plane** has a square chart. I found no gap in the power calculation, the passage from marked lifts to distinct planes, or the exhaustion of the fibers. The [PenGraph](../Schubert/PenGraph.lean) corollary makes the analytic inverse explicit in coordinates of the unmarked plane.

## The analytic power and its inverse

1. [PenBranch](../Schubert/PenBranch.lean) uses [avoid_differential](../Schubert/PenAvoidDifferential.lean) for an arbitrary exceptional affine parameter \(b\). It takes both differential assertions in the same pivot chart at the same critical plane. By `affine_line`, the vector \(V\) in this chart is the rearranged velocity of the chosen pencil. The certificate treats infinity separately as transverse.
2. For the frame map \(F\) with derivative \(D\), [PenLocalIFT](../Schubert/PenLocalIFT.lean) studies \((z,t)\mapsto(F(z)-tV,Lz)\). Since \(V\) misses the range of \(D\) and source and target have equal dimensions, a nonzero kernel vector \(k\) exists. Choose \(Lk=1\). The augmented surjectivity hypothesis solves the first component of the derivative, and adding a multiple of \(k\) solves the second. This proves invertibility. The two local inverse identities give every nearby lift in this chart. Differentiating \(F(Z(s))=F(Z(0))+f(s)V\) forces \(f'(0)=0\).
3. [PenLocal](../Schubert/PenLocal.lean) checks analyticity of the coordinate polynomials and matches their derivative with the frame differential. [PenLocalPower](../Schubert/PenLocalPower.lean) rules out a constant projection germ. Otherwise a neighborhood of zero would lie in the finite set of linear coordinates of the central frame fiber.
4. [PenLocalNormal](../Schubert/PenLocalNormal.lean) factors \(f(z)-f(0)=z^n u(z)\), where \(u(0)\ne0\). Evaluation at zero excludes order zero, and differentiation excludes order one. At a chosen root of \(u(0)\), the power map has nonzero derivative. Its local inverse provides an analytic root \(v\) of \(u\). Inverting \(z\mapsto zv(z)\) gives an analytic \(g\) with \(f(g(s))=f(0)+s^n\). The derivative of \(g\) is nonzero. `power_chart` takes its analytic inverse \(h\), giving the coordinate \(w\mapsto h(Lw-Lz)\) on the marked chart. It checks both recovery of \(s\) from the parametrization and reconstruction of every nearby lift satisfying the frame equation.

## Which points get counted

[PenSolutions](../Schubert/PenSolutions.lean) supplies an equivalence between the submodule and Grassmannian descriptions of the solution set. Row permutations preserve the one-dimensional intersections and column permutations preserve the input spans. In a fixed pivot, [framedSolution_injective](../Schubert/FiniteFrames.lean) uses the mark coefficients \((1,-\ell_i)\). The intersection line determines their vector up to a scalar, and injectivity of the frame and first coefficient one fix the scalar. The graph determines its matrix, and the remaining frame entries follow by cancellation. This gives finite lifts over the center.

[PenCurvePlane](../Schubert/PenCurvePlane.lean) carries the graph back by the inverse row permutation. The nonzero marks persist. If \(s^n=t^n\) and the projected planes agree, both lifts have the same rearranged frame. Uniqueness recovers the marked lift and the inverse coordinate recovers \(s=t\). This is exactly the injectivity of the **pair** used for counting. [PenCompanions](../Schubert/PenCompanions.lean) independently continues each of the other \(d-2\) planes using a pivot available at that plane.

[PenCount](../Schubert/PenCount.lean) chooses one small nonzero \(s\) that works for every \(n\)-th root of unity and every companion. Hausdorff separation at the central fiber persists for this finite family. The \(n\) rotations of \(s\) give \(n\) distinct planes in one fiber, disjoint from the \(d-2\) other planes. The upper bound \(n+d-2\le d\) forces \(n=2\). The bound comes independently from the transverse count and the previously established count of \(d-1\) points at exceptional members.

[PenExhaust](../Schubert/PenExhaust.lean) applies separation at both \(s\) and \(-s\). At zero the pair coincides and the available count is \(d-1\). Elsewhere the two signs are distinct and the available count is at most \(d\). In each case an injection of the listed points is surjective. [PenSquare](../Schubert/PenSquare.lean) proves \(d\ge2\) using the central solution and its fiber count before applying exhaustion. When \(d=2\) there are no companion sections. Degree one has no exceptional member.

## Analytic descent and topology

The inverse in `Power` is stated in marked coordinates. [PenGraph](../Schubert/PenGraph.lean) proves more. The analytic inverse implies a nonzero tangent of the marked lift. This tangent is vertical because the projection is the square map. If its graph component vanished, the differential equations would also kill the two tail variations. The exact [frame expansion](../Schubert/FrameMap.lean) would then have zero quadratic and cubic terms, giving an affine line in a finite fiber. Thus some entry of the unmarked graph has nonzero derivative. The scalar inverse theorem gives a two-sided analytic inverse in that single entry.

[PenDisk](../Schubert/PenDisk.lean) proves openness in the entire incidence, using a compact closed parameter disk and an open neighborhood excluding the other sections. For every \(t\) sufficiently close to \(b\), both square roots of \(t-b\) lie inside the disk. Exhaustion identifies the image on the interior. At an ordinary companion a separate neighborhood excludes the other companions and both signs of the critical branch. [PenRamification](../Schubert/PenRamification.lean) transfers these charts into the geometric pencil. `PencilTheorem.plane_chart` combines the open square chart and the two-sided analytic graph coordinate at its center. This is a local assertion in graph coordinates. It does not require a global complex manifold structure on the incidence space.

## Lean checks

Direct Lean checks passed for the eleven source modules from `PenLocalIFT` through `PenBranch` discussed above, including `PenCompanions`. Independent imports checked their 43 public declarations and seven further declarations in `PenDisk` and `PenGraph` with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

Four additional scratch proofs verified the following consequences without assuming global finiteness of the branch set.

* Two distinguished points and an injectively indexed family with the stated disjointness and exhaustion give a bijection indexed by two nested option types.
* `SimpleGerm` gives exactly \(d\) distinct unmarked solutions for **every** sufficiently close \(t\ne b\), using both small square roots.
* Under `BranchControl` each exceptional affine member is isolated, since a nearby exceptional member would have \(d-1\) solutions.
* The marked point witnessing the square condition and the length-two dual-number fiber algebra in `SimpleInput` projects to the same plane as the analytic center in `SimpleAt`. This follows from the equivalence of intrinsic regularity and tangent surjectivity.

These checks concern the local argument. Integrated compilation and whole-project kernel replay are separate checks.
