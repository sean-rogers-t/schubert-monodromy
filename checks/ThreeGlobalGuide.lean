import ThreeGlobal

/-! Public consumer. Read the assumptions on symmetry separately
from the unconditional inertia and transitivity statements. -/

open ThreePlane ThreePlane.Bridge ThreePlane.Place

#check schubert_parametrized
#check incidence_normal_trait
#check incidence_finite_flat
#check incidence_branch_iff_nonreduced
#check incidence_count
#check nonreduced_iff_drop
#check monodromy_of_nonreduced
#check incidence_equivariant
#check ThreePlane.Bridge.global_transitive
#check ThreePlane.Place.transitive
#check ThreePlane.Place.onto
#check ThreePlane.Place.specializes
#print ThreePlane.Place.Inertial
#print ThreePlane.Place.divisorialInertia
#print ThreePlane.Place.Small
#check every_inertia
#check prime_nonreduced
#print ThreePlane.Place.DenseInertia
#check symmetric_of_density

#print axioms ThreePlane.Bridge.incidence_branch_iff_nonreduced
#print axioms ThreePlane.Bridge.nonreduced_iff_drop
#print axioms ThreePlane.Bridge.monodromy_of_nonreduced
#print axioms ThreePlane.Place.transitive
#print axioms ThreePlane.Place.every_inertia
#print axioms ThreePlane.Place.prime_nonreduced
#print axioms ThreePlane.Place.symmetric_of_density
#check ThreePlane.Place.fixed_dense
#check ThreePlane.Place.symmetric_of_fixed_field
#print axioms ThreePlane.Place.fixed_dense
#print axioms ThreePlane.Place.symmetric_of_fixed_field

-- The affine calculation is unconditional. The final implication takes the
-- explicit scaling estimate below as an input.
#check absolute_orbit
#check restrict_inertial_iff
#check fixed_iff_separation
#check local_integral_derivative
#check affine_integral_derivative
#check polynomial_affine_stability
#check mixed_descent
#check scaled_vanishing
#print InfinityTest
#check fixed_of_infinity
#check symmetric_of_infinity
#print axioms ThreePlane.Place.restrict_inertial_iff
#print axioms ThreePlane.Place.polynomial_affine_stability
#print axioms ThreePlane.Place.symmetric_of_infinity
