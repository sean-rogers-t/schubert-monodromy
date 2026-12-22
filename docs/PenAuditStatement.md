# Independent statement audit of the pencil theorem

Reviewed 21 December 2026 against the manuscript’s one-input theorem, lines 120–134. **I found no missing hypothesis, vacuous case or change of cover** in [`Schubert.Special.pencil`](../Schubert/PenMain.lean). This conclusion uses the manuscript’s topological definition of monodromy and the integral Schubert presentation for the degree.

## What is general and what moves

The only inputs are positive dimensions, an ordered list with \(1\le a_j\le m\), and total \(km\). The moving index is universally quantified before the choice of the dense open. [`Flag`](../Schubert/PenFlagData.lean) records the other planes themselves and nested subspaces of dimensions \(m-a_i\) and \(m-a_i+2\). For a moving maximal condition these dimensions are zero and two.

* `General` requires a nonempty open meeting every nonempty open of the joint flag and fixed-plane parameter space. [`MatrixOpen`](../Schubert/PenZariskiFrames.lean) tests every admissible matrix representative, allowing independent bases for the bounds. The coordinate test has a witness from a finite basis. [`flagOf_surjective`](../Schubert/PenFlagRepresent.lean) covers all geometric flags, and [`openFlags_iff`](../Schubert/PenZariski.lean) compares the two frame tests. With the companion [`scheme_open`](../Schubert/PenScheme.lean), I checked that this open is the inverse image of an actual open of the product of Grassmannian schemes.
* [`Belongs`](../Schubert/PenMemberBasic.lean) fixes every other input and admits every strict intermediate plane. The quotient directions are \((t,1)\) and \((1,0)\). [`member_bij`](../Schubert/PenMemberBasic.lean) and [`homeomorph`](../Schubert/PenParam.lean) give the complete pencil, including infinity. The condition on infinity in `BranchControl` concerns a chosen coordinate, never a deletion from the pencil.

## One projection throughout

[`Total`](../Schubert/PenTotal.lean) consists of a pencil member and a solution subspace satisfying all nonzero-intersection tests. Its topology is the subspace topology from the Grassmannians, whose graph charts are checked in [AnalyticPlaneChart](../Schubert/AnalyticPlaneChart.lean). `exchange` and `exchangeTotal` interchange the two membership proofs for transversality and pencil membership. Both preserve all geometric coordinates.

[`FullMonodromy`](../Schubert/PenProjection.lean) uses Mathlib’s loop-lifting action on the restriction of this projection to the entire transverse pencil. `sheets` reads the actual solution plane. Path connectedness supplies a base point, and surjectivity holds at every base point. Thus the realizing loops already vary only the chosen input. The core statement quantifies over the pencil. A theorem phrased on the larger transverse slice with only the other inputs fixed is a separate corollary.

The complement of the ordinary base is defined through ambient transversality. I checked independently in Lean that **every member** belongs to the ambient maximal finite open and that membership in the ambient branch set is equivalent to a unique failure of local invertibility on the restricted projection. At that same solution, intrinsic regularity fails and [`IndexTwo`](../Schubert/PenIndex.lean) gives open source and target coordinates with projection \(s\mapsto s^2\). [`OneDouble`](../Schubert/PenIndex.lean) requires every other point above that value to be locally ordinary. [`PenDisk`](../Schubert/PenDisk.lean) proves openness in the whole incidence, ruling out extra local sheets. The framed analytic inverse is in [`Power`](../Schubert/PenCurvePlane.lean).

The scheme assertions in the core statement concern the ambient projection and its fibers. [`DegreeAt`](../Schubert/SpecialDirect.lean) uses local lengths, and [`Intersection.minors`](../Schubert/IntersectionScheme.lean) identifies the unmarked equations on local test rings. The restricted projection itself is formalized as a proper topological branched cover. The theorem does not construct a separate algebraic curve over a projective-line scheme or identify the integral presentation with an independently built cohomology ring.

## Independent Lean tests

I imported the compiled `Schubert.PenMain` with Lean 4.37.1 through standard input. I derived surjectivity, finite fibers of size \(d\) or \(d-1\), the action under every numbering by \(\mathrm{Fin}\,d\), the branch comparisons above and bijectivity in degree one. I also checked these cases.

| Dimensions and weights | Consequence checked |
|---|---|
| \((2,3)\), \((3,2,1)\) | Each choice of moving index gives a general pencil with empty branch and bijective projection. |
| \((3,2)\), \((2,1,1,1,1)\) | Moving the maximal input gives \(A=0\) and an actual branch value with exactly one index-two point. |
| \((2,2)\), four ones | For every moving index the degree is two and every branch fiber is a singleton. The second column height after step two distinguishes the possible Pieri paths, giving the upper bound. |
| \((4,2)\), a two followed by six ones | Three explicit Pieri paths give \(d\ge3\). Moving the maximal input gives nonempty branch and both a ramified and a distinct ordinary point above each branch value. |

The main import checked 28 project declarations and 13 scratch results with `#print axioms`. A separate import of the scheme, fixed-input and inertia companions checked four further results, including local transpositions arbitrarily close to each branch value on the same cover with full monodromy. All 45 reports listed only `propext`, `Classical.choice` and `Quot.sound`. The scratch tests were in memory. Project-wide build and kernel replay are separate checks.

## Follow-up on analytic charts and ordered choices

[`Special.one_input`](../Schubert/PenTheorem.lean) covers **every point of the unmarked incidence**. I checked in Lean that [`LocalPower z 1`](../Schubert/PenHolomorphic.lean) is equivalent to intrinsic regularity and `LocalPower z 2` to its failure. Exactly one point of each branch fiber has the square chart. The [ordinary section](../Schubert/PenAnalyticRegular.lean) only needs regularity at the chosen solution and line intersections throughout that fiber.

* [`affine_square`](../Schubert/PenGraph.lean) uses an affine coordinate of the same pencil. I checked that on a smaller open chart all solution graph entries are analytic and one entry has nonzero derivative and recovers the parameter analytically throughout. This is an explicit local analytic description in ordinary coordinates.
* [`recenter`](../Schubert/PenRecenter.lean) moves infinity to an affine chart. I independently put any chosen member at infinity by replacing the two leading basis vectors \((v,x)\) with \((bv+x,v)\) for a finite parameter \(b\). For the moving maximal input in the \((4,2)\) test above, Lean then verified both a square chart and an ordinary chart at distinct points above this same infinity.
* [`InOrder`](../Schubert/PenOrder.lean) allows general stationary planes first and general bounds second. I checked that the inner open contains flags with those exact stationary planes and that the analytic conclusion applies there. [`slice_ambient`](../Schubert/PenSliceRange.lean) gives a homeomorphism onto precisely the open of moving planes making the resulting tuple transverse. `SliceFull` supplies nonemptiness.

The follow-up import of `Schubert.PenTheorem` checked 19 project declarations and seven in-memory results. All 26 axiom reports listed only the same three standard dependencies.
