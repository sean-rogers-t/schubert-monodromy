import ThreeBridge

/-! Independent consumer of the public interface. The first group of
statements gives the two geometric actions and their comparison.
The remaining statements expose the hypotheses on the proof route. -/

open ThreePlane ThreePlane.Bridge

#check scheme_monodromy
#check incidence_equivariant
#check incidence_transitive
#check incidence_monodromy
#check monodromy_of_drop
#check incidence_count
#check incidence_branch_iff
#check geometric_cell_finite
#check incidence_finite_flat
#check incidence_normal_trait
#check incidence_normal_over
#check incidence_domain_over
#check schubert_parametrized
#check packed_frame_height_one
#check exists_lower
#check detector
#check equations_map
#check allLifts
#check allLifts_natural
#check exists_graph_for_fiber
#check fullAlgebra
#check branch_iff
#check ThreePlane.Trait.isFinite_stalk_of_finite_lifts
#check genericPlanes_natural

#print axioms ThreePlane.Bridge.scheme_monodromy
#print axioms ThreePlane.Bridge.incidence_equivariant
#print axioms ThreePlane.Bridge.incidence_transitive
#print axioms ThreePlane.Bridge.incidence_monodromy
#print axioms ThreePlane.Bridge.incidence_count
#print axioms ThreePlane.Bridge.incidence_branch_iff
#print axioms ThreePlane.Bridge.schubert_parametrized
#print axioms ThreePlane.Bridge.incidence_finite_flat
#print axioms ThreePlane.Bridge.incidence_normal_trait
