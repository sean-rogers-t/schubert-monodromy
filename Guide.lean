import Schubert

/-!
# One-input pencils

The conclusion below starts from the dimensions and special conditions.
Read the definitions of the projection, the action, and the two powers
before working through the proof. PENCIL.md gives the proof map.
-/
#check Schubert.Special.one_input
#check Schubert.Special.pencil
#print Schubert.OneInput.PencilTheorem
#print Schubert.OneInput.FullMonodromy
#print Schubert.OneInput.SimpleBranchAt
#print Schubert.OneInput.LocalPower
#print Schubert.OneInput.AffineParam
#print Schubert.OneInput.PlaneChart
#print Schubert.OneInput.InOrder
#print Schubert.OneInput.General
#print Schubert.PenFlag.Flag
#print Schubert.PenMember.Belongs
#print Schubert.OneInput.Total
#print Schubert.OneInput.projection
#print Schubert.OneInput.branchValues
#print Schubert.OneInput.IndexTwo
#print Schubert.OneInput.OneDouble
#check Schubert.OneInput.PencilTheorem.fiber_size
#check Schubert.OneInput.PencilTheorem.numbered
#check Schubert.OneInput.PencilTheorem.powers_iff
#check Schubert.OneInput.PencilTheorem.local_transposition
#check Schubert.OneInput.PencilTheorem.degree_one

/-!
## Pencil parameters and action on the entire ordinary locus
-/
#check Schubert.PenFlag.flagOf_surjective
#check Schubert.PenFlag.opens_meet
#check Schubert.PenZariski.openFlags_iff
#check Schubert.PenScheme.scheme_open
#check Schubert.PenMember.member_bij
#check Schubert.PenParam.homeomorph
#check Schubert.Analytic.pencil_roots
#check Schubert.PenFamily.family
#check Schubert.PenTopo.transport
#check Schubert.PenMotion.full_of_vertical_swap
#check Schubert.PenNormal.normal
#check Schubert.PenNormal.through
#check Schubert.Analytic.swap_near
#check Schubert.PenPresent.on_each_line
#check Schubert.OneInput.symmetric_open
#check Schubert.OneInput.full_monodromy

/-!
## All members, tangency, and analytic charts
-/
#check Schubert.PenAvoid.avoid_branch
#check Schubert.PenSimple.augmented
#check Schubert.PenAvoid.avoid_differential
#check Schubert.PenBad.open_bad
#check Schubert.PenLocal.power_chart
#check Schubert.PenSolutions.same_lift
#check Schubert.PenCount.bound
#check Schubert.PenSolutions.square
#check Schubert.PenDisk.embed
#check Schubert.OneInput.ramification
#check Schubert.OneInput.branch_open
#check Schubert.OneInput.all_degrees
#check Schubert.OneInput.proper
#check Schubert.OneInput.connected
#check Schubert.PenLocal.graph_inverse
#check Schubert.OneInput.recenter
#check Schubert.OneInput.regular_section
#check Schubert.OneInput.PencilTheorem.affine_square
#check Schubert.OneInput.PencilTheorem.ordinary_chart

/-!
## Fixing the other inputs first
-/
#check Schubert.OneInput.stationary_open
#check Schubert.OneInput.freeze_open
#check Schubert.OneInput.slice_joined
#check Schubert.OneInput.slice_ambient
#check Schubert.OneInput.enlarge
#check Schubert.Special.one_plane
#check Schubert.Special.pencil_ordered
#check Schubert.Special.pencil_scheme
#check Schubert.PencilChecks.maximal
#check Schubert.PencilChecks.all_maximal

/-!
# Reading the ramification-divisor proof

Open this file in a Lean editor. Use the infoview to inspect a statement
and Go to Definition to inspect its proof. Start with Special.schubert for numerical parameters or Special.direct
for arbitrary finite index sets.
Section 37 gives the degree-one test and the unique point coefficient.
Sections 38 to 44 supply additional checks and the reduced-scheme result.

The chart with fixed pivots and the freely moving frame chart are distinct.
The former proves results in the true free normalized coordinates. The
latter supplies target equations and proves the branch order and uniqueness
in moving frames. Sections 7 to 9 descend the calculation on based
Grassmannian points and local rings over the generic divisor field.
Sections 10 to 12 compare the global marked projection with that calculation.
Sections 13 to 15 construct the schemes and discharge the model hypothesis.
Sections 17 to 23 treat the global geometry. Sections 25 to 30 prove the
topological assertion on all solutions. Sections 31 to 37 identify the
degree and give the direct theorem.
-/

open Schubert

#check Schubert.Special.schubert
#check Schubert.Special.direct
#check Schubert.Special.main
#check Schubert.Divisorial.reduced_branch

/-!
## 1. Local statements and their exact hypotheses

Survives uses the same point for the two finiteness hypotheses and the
Jacobian. GenericDivisor means height one and generation by fractions.
The global arguments in sections 19 and 20 remove this local hypothesis.
-/
#print Schubert.Derivative.GenericDivisor
#print Schubert.FrameMap.Survives
#check Schubert.Chart.ramification_divisor
#check Schubert.FrameMap.ramification_divisor
#check Schubert.FrameMap.Survives.unique_prime
#check Schubert.FrameMap.Survives.exactly_one
#print Schubert.Descent.IncidenceLifts
#print Schubert.Descent.Ramification
#check Schubert.Descent.ramification_descent
#check Schubert.Intrinsic.one_critical
#check Schubert.Intrinsic.all_lines

/-!
## 2. Deriving the two estimates in DivisorBounds

The normal spaces of the active mark matrix and the stacked equations
have total dimension at most one. The second bound is needed only when
the first defect equals one. The two proofs below work with arbitrary
support, before asking whether the marks are dependent.
-/
#print Schubert.Bounds.Expected
#print Schubert.DivisorBounds
#check Schubert.Derivative.genericPoint
#check Schubert.Derivative.GenericDivisor.tangent
#check Schubert.Normal.two_blocks
#check Schubert.Infinitesimal.bounds_of_defect
#check Schubert.Framed.divisorBounds
#check Schubert.Slice.divisorBounds

/-!
## 3. Ruling out missing directions and missing indices

The finite-fiber contradiction produces a whole family of actual solution
planes when the active marks lie in a hyperplane. The second variation,
holding marks fixed, bounds the deficiency of the active tensor columns.
-/
#print Schubert.FiberData
#check Schubert.Family.injection
#check Schubert.Bounds.common_upper
#check Schubert.finite_span
#check Schubert.Motion.active_codim_le
#check Schubert.Framed.full_support
#check Schubert.Augmented.divisor_theorem

/-!
## 4. The normalized chart

The actual input spaces, projected equations and intersection lines are
identified. A single free entry gives the determinant test. An independent
parametrization compares the resulting height-one prime with a fixed ideal.
-/
#print Schubert.Chart.data
#check Schubert.ChartInputs.intersection
#check Schubert.ChartInputs.mem_ker_iff
#check Schubert.Chart.input_frames
#check Schubert.Derivative.GenericDivisor.simple_rational
#check Schubert.Param.specialize
#check Schubert.Slice.unique_prime
#check Schubert.Chart.unique_lift

/-!
## 5. Differential of the forgetful map and the generic fiber

The input frames move freely in this calculation. The differential reduces
by invertible changes over a commutative ring. Finite geometric fiber implies
algebraicity by the action of field embeddings.
-/
#print Schubert.FrameMap.forget
#check Schubert.FrameMap.square_zero
#check Schubert.FrameMap.differential_block
#check Schubert.FrameMap.finite_frames
#check Schubert.FrameMap.algebraic_of_finite_fiber
#check Schubert.Derivative.rigid
#check Schubert.Derivative.extend
#check Schubert.FrameMap.transverse
#check Schubert.FrameMap.common_tangent
#check Schubert.FrameMap.unique_graph
#check Schubert.FrameMap.Survives.unique_ramified

/-!
## 6. Divisors, fields and the exact ramification index

Uniqueness over an algebraic closure forces equality of function fields.
The target prime has height one. Image velocities give the lower bound
on pullback order. The adjugate gives the upper bound in the polynomial
ring itself. The main proof does not require a local normal form.
-/
#check Schubert.FrameMap.birational
#check Schubert.Derivative.target_height
#check Schubert.FrameMap.Survives.branch
#check Schubert.FrameMap.image_velocity
#check Schubert.FrameMap.scaled_preimage
#check Schubert.Branch.pullback_order_two
#check Schubert.FrameMap.Survives.index_two

/-!
## 7. Removing the chart restriction on competing planes

'Critical' uses the projection of compatible subspace velocities.
The intersection-rank bound and the comparison of the velocity images
give line intersections on the entire fiber over every extension of K.
-/
#print Schubert.GrassField.compatible
#print Schubert.Intrinsic.Critical
#check Schubert.Intrinsic.allowed_eq_range
#check Schubert.Intrinsic.derive_allowed
#check Schubert.Intrinsic.unique_plane
#check Schubert.Intrinsic.intrinsic_iff
#check Schubert.Intrinsic.regular_bound
#check Schubert.Intrinsic.regular_lines
#check Schubert.Intrinsic.graph_line

/-!
## 8. The actual projection on based local points

The reduction map ρ from a test K-algebra R to K takes nonunits to zero.
A solution or input lift in the statements below is an arbitrary element
of Module.Grassmannian with the prescribed special fiber. Its quotient
rank is the Grassmannian index. The projection has no frame variables.
-/
#print Schubert.Descent.Reduces
#print Schubert.Descent.InputLifts
#print Schubert.Descent.forgetPlane
#print Schubert.Jet.TestPoint
#check Schubert.GrassGraph.projection_lift
#check Schubert.Descent.based_graph
#check Schubert.FrameMap.meetsChart_iff_maximalMinorsVanish
#check Schubert.FrameMap.openTail_lift
#check Schubert.Descent.incidence_iff
#check Schubert.Descent.unmark_bijective
#check Schubert.Descent.toIncidence_bijective
#check Schubert.Descent.inputs
#check Schubert.Descent.incidence
#check Schubert.Descent.inputs_natural
#check Schubert.Descent.incidence_natural
#check Schubert.Descent.forgetPlane_pullback

/-!
## 9. Ramification in the local rings

These are actual localizations of quotients by the full equation ideals.
The second jet excludes the cube of the entire maximal ideal.
-/
#print Schubert.Descent.targetI
#print Schubert.Descent.sourceI
#check Schubert.Descent.slice_pull
#check Schubert.Descent.local_index
#check Schubert.Descent.has_chart
#check Schubert.Descent.source_direction
#check Schubert.Descent.target_direction
#check Schubert.Descent.slice_onto
#check Schubert.Jet.slice_cube
#check Schubert.Descent.sliced_order
#check Schubert.Descent.pullback_apply
#check Schubert.Descent.exists_ramified_chart

/-!
## 10. Global marked incidence

The first statements work without representing schemes. The GrassModels
hypothesis below supplies only the individual Grassmannians on affine
tests. The closed incidence subscheme and projection are constructed.
-/
#check Schubert.Descent.mapPlane_comp
#print Schubert.Global.Total
#check Schubert.Global.incidenceMorphism
#check Schubert.Global.incidenceIdeal_map
#check Schubert.Global.finite_fiber_iff
#check Schubert.Global.survives_of_geometric
#check Schubert.Global.closed_rule
#print Schubert.Global.GrassModels
#check Schubert.Global.GrassModels.exists_closed
#check Schubert.Global.GrassModels.marked_nat
#check Schubert.Global.GrassModels.proj_eq
#check Schubert.Global.Model.liftsEquiv
#check Schubert.Global.Model.valuative
#check Schubert.Global.Model.quasiCompact
#check Schubert.Global.Model.proj_separated
#check Schubert.Global.Model.finite_type
#check Schubert.Global.Model.proper

/-!
## 11. The largest finite open and based comparison

The open belongs to the marked scheme. An unmarked solution with a
two-dimensional intersection already yields infinitely many geometric
markings. The last theorem assumes a framed generic divisor point.
-/
#check Schubert.ProperOpen.mem_iff_finite_geometric
#check Schubert.Global.GrassModels.finite_open_comparison
#check Schubert.Global.GrassModels.finite_open_base_change
#check Schubert.Global.Model.unmarkedLocal
#check Schubert.Global.meetsLine_iff_unique
#check Schubert.Global.Model.survives
#check Schubert.Global.GrassModels.co_ranks
#check Schubert.Global.Model.based_square
#check Schubert.Global.Model.scheme_pullback
#check Schubert.Global.GrassModels.ramification_on_finite_open

/-!
## 12. The unmarked scheme on the same open

Read Determinantal as testing all sums of endomorphisms killing H and
the input respectively. The local tests here require no coefficient field.
The closed immersion has the stated image on arbitrary test schemes.
-/
#print Schubert.Global.Determinantal
#check Schubert.Global.rankOne_span
#check Schubert.Global.line_eq_intersection_global
#check Schubert.Global.det_iff_marks
#print Schubert.Global.GrassModels.unmarkedCondition
#check Schubert.Global.GrassModels.local_unmark_iff
#check Schubert.Global.GrassModels.unmarked_comparison
#check Schubert.Global.GrassModels.iso_unmarked

/-!
## 13. Affine quotient charts and their overlaps

A chart fixes the columns of an ordered pivot list to the identity.
The change from p to q is left multiplication by the inverse q-block
of the p-matrix. These statements apply to arbitrary test rings.
-/
#print Schubert.Atlas.IsChart
#check Schubert.Atlas.chart_field
#check Schubert.Atlas.chart_open
#check Schubert.Atlas.chart_iff
#check Schubert.Atlas.pivotPolynomial
#check Schubert.Atlas.freeEntry_card
#check Schubert.Atlas.repeated_pivot
#check Schubert.Atlas.boundary_unique
#check Schubert.Atlas.plane_excess
#check Schubert.Atlas.overlap_principal
#check Schubert.Atlas.transition_cocycle
#check Schubert.Atlas.transition_adjugate
#check Schubert.Atlas.Data.cocycle
#check Schubert.Atlas.grass_overlap
#check Schubert.Atlas.grass_transition

/-!
## 14. Descent and representability

Read grassPoints_natural together with grassPoints. The last result
represents Mathlib's tensor-product functor for a finitely generated
module over a commutative ring via the relative affine functor of points.
-/
#check Schubert.Atlas.plane_glue
#check Schubert.Atlas.Data.exists_family
#check Schubert.Atlas.Data.exists_morphism
#check Schubert.Atlas.grassPoints
#check Schubert.Atlas.grassPoints_natural
#check Schubert.Atlas.grassPoints_chart
#print Schubert.Atlas.grassModels
#print Schubert.Atlas.overPoints
#check Schubert.Atlas.relationIdeal_map
#check Schubert.Atlas.quotientPoints_natural
#check Schubert.Atlas.presentationIso
#check Schubert.Atlas.grassmannian_representable

/-!
## 15. Incidence with the constructed Grassmannians

None of the following statements takes a representing model as an
argument. The last statement still requires a qualifying divisor point.
-/
#check Schubert.Atlas.projection
#check Schubert.Atlas.finite_open
#check Schubert.Atlas.finite_base_change
#check Schubert.Atlas.unmarked
#check Schubert.Atlas.ramification

/-!
## 16. Other portions of the manuscript

The one-input pencil theorem is a separate question. For the actual
action on the full transverse open see sections 27 and 28.
-/
#check Schubert.quotientSolutions
#check Schubert.Pencil.movingPointEquiv
#check Schubert.Pencil.chart_exhausts
#check Schubert.Pencil.finite_chart_iff
#check Schubert.Coloring.cyclic_optimal
#check SchubertPermutations.transitive_generated_by_transpositions
#check SchubertPermutations.normal_contains_transposition
/-!
## 17. Dominance and generic finiteness

Start with incidence_finiteness. The base field is the first argument
of Relative.projection. The prime-height version applies on any affine
open of the Grassmannian product.
-/
#check Schubert.Relative.incidence_finiteness
#check Schubert.Relative.affine_primes
#check Schubert.Relative.incidence_in_every_codim_one_fiber
#check Schubert.Cyclic.exists_marks
#check Schubert.Witness.exists_transverse
#check Schubert.FrameMap.pullback_injective
#check Schubert.FrameMap.exists_generic_lift
#check Schubert.Elimination.primitive_equation
#check Schubert.Elimination.finite_fiber
#check Schubert.Reindex.presents
#check Schubert.Elimination.in_finite_open
#check Schubert.ThreePoints.coheight_two
#check Schubert.Relative.local_family
#check Schubert.Relative.genericInput_generic
#check Schubert.Relative.irreducible_source
#check Schubert.FrameMap.generic_no_critical
#check Schubert.FrameMap.generic_framed_equiv
#check Schubert.Witness.generic_lifting_tests
#check Schubert.Relative.generic_etale_of_open
/-!
## 18. Smooth schemes and the entire finite étale cover

Use marked_cover for the proper projection and its opens over the
coefficient field. The intrinsic test is for all field-valued lifts,
including ones outside the first coordinate chart.
-/
#check Schubert.Relative.base_smooth
#check Schubert.Relative.marked_smooth
#check Schubert.Relative.marked_cover
#check Schubert.Relative.coheight_iff_principal
#check Schubert.Relative.etale_iff_regular
#check Schubert.ProperOpen.branch_eq

/-!
## 19. Branch divisors

Start with generic_branch_theorem and branch_dichotomy. The assumption
is nonemptiness on the intrinsic finite open. The last clause of the
generic theorem concerns actual stalks after extending the base to a
field representing the generic lift. No nonemptiness assertion based
on the intersection number is used.
-/
#check Schubert.Divisorial.generic_branch_theorem
#check Schubert.Divisorial.branch_dichotomy
#print Schubert.ProperOpen.branch
#print Schubert.ProperOpen.ramification
#print Schubert.Divisorial.RationalAt
#print Schubert.Stalk.ExactSquare
#check Schubert.Divisorial.top_specializes
#check Schubert.Divisorial.TopFrame.generalizes
#check Schubert.Divisorial.critical_generic
#check Schubert.Divisorial.locus_eq
#check Schubert.Divisorial.AtFrame.coheight_le_one
#check Schubert.Relative.principal_coheight
#check Schubert.Divisorial.unique_over
#check Schubert.FiberDescent.UniqueOver.bijective
#check Schubert.BranchChart.residue_rational
#check Schubert.Stalk.solution_stalks
#check Schubert.Relative.square_of_survives
/-!
## 20. Nonemptiness, classification, and the original local rings

The count here is the number of geometric solutions over the scheme
generic point. The product comparison in the integral Schubert
presentation is in sections 31 to 37.
-/
#print Schubert.Divisorial.sheetCount
#check Schubert.Divisorial.degree_classification
#check Schubert.Divisorial.degree_one
#check Schubert.Divisorial.branch_theorem
#print Schubert.Divisorial.IndexTwo
#check Schubert.Divisorial.general_branch_planes
#check Schubert.Divisorial.branch_of_witness
#check Schubert.Divisorial.branch_nonempty
#check Schubert.Divisorial.index_of_frame
#check Schubert.Sheets.Cover.nontrivial

/-!
## 21. Ordered pairs of generic solutions and the base stalk
-/
#check Schubert.Sheets.generic_double_transitive
#print Schubert.Trait.Chart
#check Schubert.Trait.affine
#check Schubert.Trait.Chart.lift_local
/-!
## 22. The simple branch over a common open, including geometric points
-/
#check Schubert.Relative.spread_square
#check Schubert.Divisorial.geometric_marked
#check Schubert.Divisorial.geometric_branch

/-!
## 23. Absolute Galois action on geometric generic planes

All special problems in characteristic zero. This is an algebraic
permutation representation. Sections 25 to 28 construct the complex
loops and their actual action independently.
-/
#check Schubert.Divisorial.algebraic_monodromy
#print Schubert.Sheets.unframedAction
#print Schubert.Sheets.Geometric
#check Schubert.Divisorial.full_at_branch
#check Schubert.Trait.Chart.planesEquiv
#check Schubert.Trait.Chart.planes_action
#check Schubert.Trait.Chart.full_of_drop
#check Schubert.Trait.fraction
#check Schubert.Trait.Chart.indices
#check Schubert.Trait.card_drop
#check Schubert.Inertia.card
#check Schubert.Inertia.special_card
#check Schubert.Inertia.orbit
#check Schubert.Inertia.affine_transposition
/-!
## 24. Independent degree-one test via horizontal strips
-/
#print Schubert.Pieri.Path
#print Schubert.Pieri.degree
#check Schubert.Pieri.classification
#check Schubert.Pieri.geometric_comparison

/-!
## 25. Independent frames and quadratic arcs
-/
#print Schubert.Analytic.projection
#check Schubert.Analytic.actual
#check Schubert.Analytic.count
#check Schubert.FrameArc.direction
#check Schubert.FrameArc.Direction.target
/-!
## 26. The actual simple branch, its length and nearby sheets
-/
#check Schubert.Divisorial.geometric_double
#check Schubert.Cycles.length_double
#check Schubert.Divisorial.branch_length
#check Schubert.Divisorial.generic_drop
#check Schubert.Divisorial.fold_with_count
#check Schubert.Trait.planes_count
#check Schubert.Trait.Chart.rank
#check Schubert.Divisorial.transverse_neighborhood
#check Schubert.Divisorial.transverse_count
#check Schubert.Divisorial.transverse_iff
#check Schubert.FrameArc.branch_bijective
#check Schubert.FrameArc.regular_other

/-!
## 27. The complex topology and lifting loops
-/
#print Schubert.Analytic.planeTopology
#print Schubert.Analytic.Transverse
#print Schubert.Analytic.Incidence
#print Schubert.Analytic.project
#print Schubert.Analytic.action
#check Schubert.Analytic.cover_of_constant
#check Schubert.Analytic.cover_of_sections
#check Schubert.Analytic.swap_of_arc
#check Schubert.Analytic.analytic_diff
#check Schubert.Analytic.inverse
#check Schubert.Analytic.swap_of_inverse
#check Schubert.Analytic.covering
#check Schubert.Analytic.full
#check Schubert.Analytic.double_transitive
#check Schubert.Analytic.full_of_swap
#check Schubert.Analytic.full_transfer
#check Schubert.Analytic.unframed_action
#check Schubert.Analytic.locus_connected
#check Schubert.Analytic.transverse_cover
#check Schubert.Analytic.continuous_input
#check Schubert.Analytic.same_degree
#check Schubert.Analytic.monodromy
#check Schubert.Analytic.topological_theorem

/-!
## 28. Determinantal intersection, actual lengths and the action on its solutions
-/
#print Schubert.Cycles.fundamental
#check Schubert.Intersection.closed
#check Schubert.Intersection.minors
#check Schubert.Intersection.etale
#check Schubert.Intersection.sections
#check Schubert.Cycles.points
#check Schubert.Cycles.coefficient
#check Schubert.Cycles.stalk_length
#check Schubert.Cycles.degree
#check Schubert.Intersection.cycle
#check Schubert.Intersection.degree
#check Schubert.Analytic.action_apply
#check Schubert.Analytic.locus_open
#check Schubert.Analytic.transverse_theorem

/-!
## 29. Closed points of the branch and prescribed lines
-/
#check Schubert.Divisorial.closedInputs
#check Schubert.Divisorial.closedMarked
#check Schubert.Divisorial.closed_projection
#check Schubert.Divisorial.closure_closed_branch
#check Schubert.Divisorial.exists_closed_branch
#check Schubert.Maximal.regular_iff
#check Schubert.Maximal.count_expand
#check Schubert.Maximal.regular_expand
/-!
## 30. Fixed maximal conditions and analysis on the full Grassmannian
-/
#check Schubert.Divisorial.count_of_regular
#check Schubert.Divisorial.maximal_reduction
#check Schubert.Analytic.local_columns_split
#check Schubert.Analytic.continuousAt_plane_range
#check Schubert.Analytic.planeT2

/-!
## 31. The antidiagonal degeneration and the Pieri bijection
-/
#print Schubert.Staircase.sX
#print Schubert.Staircase.Low
#print Schubert.Staircase.ColumnEq
#print Schubert.Staircase.Slice
#print Schubert.Staircase.Position
#print Schubert.Staircase.Valid
#print Schubert.Staircase.Lift
#check Schubert.Staircase.weighted_bound
#check Schubert.Staircase.solution_map
#check Schubert.Staircase.count_tuple
#check Schubert.Staircase.fixed_mds
#check Schubert.Staircase.tail_mds
#check Schubert.Staircase.complements
#check Schubert.Staircase.slice_exists
#check Schubert.Staircase.exists_position
#check Schubert.Staircase.Valid.saturated
#check Schubert.Staircase.Valid.maximal
#check Schubert.Staircase.equiv
#check Schubert.Staircase.card
#check Schubert.Staircase.Track.power_eq
#check Schubert.Staircase.Track.on_run
#check Schubert.Staircase.Track.deformation_low
#check Schubert.Staircase.Valid.lift

/-!
## 32. Local uniqueness, existence, and compactness
-/
#check Schubert.Staircase.minimal
#check Schubert.Staircase.minor_zero
#check Schubert.Staircase.minor_start
#check Schubert.Staircase.slot
#check Schubert.Staircase.implicit_equations
#check Schubert.Staircase.Slice.unique_near
#check Schubert.Staircase.Slice.exists_near
#check Schubert.Staircase.to_sphere
#check Schubert.Staircase.Position.compact
#check Schubert.Staircase.Position.enumeration
#check Schubert.Staircase.projective_count
#check Schubert.Staircase.degree_fin

/-!
## 33. All ordered problems and geometric degree
-/
#check Schubert.Pieri.geometric_relabel
#check Schubert.Pieri.geometric_degree
#check Schubert.Pieri.symmetric_monodromy
/-!
## 34. The general branch on actual complex input tuples
-/
#print Schubert.Divisorial.SimpleInput
#print Schubert.Intrinsic.intersectionMap
#check Schubert.Trait.free_near
#check Schubert.Trait.fiber_length
#check Schubert.Trait.Chart.length_indices
#check Schubert.Trait.Chart.rational_drop
#check Schubert.Divisorial.free_branch_open
#check Schubert.Divisorial.closed_drop_at
#check Schubert.Divisorial.closed_double
#check Schubert.Analytic.spaceClosed
#check Schubert.Analytic.branch_iff_nontransverse
#check Schubert.Analytic.branch_inputs
#check Schubert.Intrinsic.line_regular_iff
#check Schubert.Analytic.transverse_bijective

/-!
## 35. Chern variables, alternants, and multiplication
-/
#print Schubert.Alternant.integral
#print Schubert.Presentation.Gr
#print Schubert.Presentation.relations
#print Schubert.Presentation.sigma
#print Schubert.Presentation.point
#check Schubert.Alternant.Delete.convolution
#check Schubert.Alternant.jacobiTrudi
#check Schubert.Alternant.Exchange.pair_involutive
#check Schubert.Alternant.Exchange.bad_sum
#check Schubert.Alternant.pieri
#check Schubert.Alternant.delta_mul
#check Schubert.Alternant.coeff_alt
#check Schubert.Alternant.coeff_product
#check Schubert.Alternant.integral_eq
#check Schubert.Presentation.chern
#check Schubert.Presentation.relations_finite
#check Schubert.Presentation.point_pow
#check Schubert.Presentation.schur_mul
#check Schubert.Presentation.product_rule
#check Schubert.Presentation.out_of_bounds

/-!
## 36. The integral quotient, its basis, and its top coordinate
-/
#print Schubert.Presentation.Shape
#print Schubert.Presentation.basisClass
#print Schubert.Presentation.integrate
#print Schubert.Presentation.number
#check Schubert.Presentation.high_column
#check Schubert.Presentation.nonzero_delta
#check Schubert.Presentation.vanish
#check Schubert.Presentation.integrate_mk
#check Schubert.Presentation.point_degree
#check Schubert.Presentation.top_multiple
#check Schubert.Presentation.complete_generate
#check Schubert.Presentation.span_basisClass
#check Schubert.Presentation.independent
#check Schubert.Presentation.schubertBasis
#check Schubert.Presentation.coordinate
#check Schubert.Presentation.top_coordinate
#check Schubert.Presentation.integral_unique
#check Schubert.Presentation.number_cast
#check Schubert.Presentation.product_iff

/-!
## 37. Direct theorem for special Schubert problems
-/
#print Schubert.Special.FullAction
#print Schubert.Special.SimpleBranch
#check Schubert.Special.count
#check Schubert.Special.intersection_number
#check Schubert.Special.cycle_integral
#check Schubert.Special.full
#check Schubert.Special.simple
#check Schubert.Special.main
/-!
## 38. Duality and the Chern class interpretation
-/
#print Schubert.Presentation.ChernPair
#check Schubert.Presentation.integral_schur
#check Schubert.Presentation.integral_dual
#check Schubert.Presentation.perfectPairing
#check Schubert.Presentation.perfectPairing_apply
#check Schubert.Presentation.ChernPair.hom
#check Schubert.Presentation.ChernPair.sigma_eq
#check Schubert.Presentation.ChernPair.product
#check Schubert.Presentation.ChernPair.evaluation
#check Schubert.Presentation.ChernPair.standard
#check Schubert.Special.chern_degree
#check Schubert.Special.chern_action
#check Schubert.Special.remove_maximal

/-!
## 39. Unmarked transversality with no restriction on intersection dimension
-/
#check Schubert.FirstOrder.velocityEquiv
#check Schubert.FirstOrder.determinant_iff
#check Schubert.FirstOrder.determinant_large
#check Schubert.FirstOrder.allKernelEquiv
#check Schubert.Analytic.transverse_iff_rigid
#check Schubert.Analytic.transverse_dual

/-!
## 40. Reduced closed subschemes and the dense-open isomorphism
-/
#check Schubert.RedClosure.fieldOfClosure
#check Schubert.RedClosure.birational_of_algEquiv
#check Schubert.RedClosure.rational
#check Schubert.RedClosure.iso_open
#check Schubert.RedClosure.map_birational
#check Schubert.Divisorial.reduced_branch

/-!
## 41. Scheme dimensions and charts at arbitrary input points
-/
#check Schubert.Relative.base_chart
#check Schubert.Relative.base_birational
#check Schubert.RedClosure.generic_finite_field
#check Schubert.RedClosure.trdeg_of_quasiFinite
#check Schubert.Relative.base_trdeg
#check Schubert.Relative.marked_trdeg
#check Schubert.Dimension.integral
#check Schubert.Dimension.affine
#check Schubert.Dimension.on_affine
#check Schubert.Dimension.scheme
#check Schubert.Dimension.input
#check Schubert.Dimension.marked
#check Schubert.Dimension.divisors

/-!
## 42. Degree of the unmarked intersection including the double point
-/
#check Schubert.Cycles.finite_residue
#check Schubert.Cycles.degree_double
#check Schubert.Cycles.lift_length
#check Schubert.Cycles.fiber_degree
#check Schubert.Intersection.finite_of_open
#check Schubert.Intersection.lifts
#check Schubert.Intersection.simple_degree

/-!
## 43. Combined theorem with both cycle comparisons
-/
#print Schubert.Special.ReducedDivisor
#print Schubert.Special.DegreeAt
#print Schubert.Special.BranchCycles
#check Schubert.Special.reduced
#check Schubert.Special.transverse_degree
#check Schubert.Special.branch_cycles
#check Schubert.Special.direct

/-!
## 44. Local parameters, Euclidean charts and the numerical theorem

The final statement uses the signed integral in the explicit Schubert
presentation. The formula in the theorem includes the actual dimensions
of the input subspaces, as opposed to the ranks of their quotients.
-/
#check Schubert.Relative.base_dvr
#check Schubert.Relative.marked_dvr
#check Schubert.Analytic.Plane.good_open
#check Schubert.Analytic.Plane.graphChart
#check Schubert.Analytic.Plane.euclidean
#check Schubert.Special.schubert
