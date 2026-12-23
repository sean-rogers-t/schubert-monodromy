module

public import ThreeGlobal.Conclusion
public import ThreeGlobal.Fixed

/-!
# The remaining base-field input

The fixed-field premise is independent of the partitions. It is intended
for algebraically closed constants in characteristic zero. Its proof is
outside the present formalization.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


theorem symmetric_of_fixed_field {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (base : ∀ z : Generic K ι n, (∀ σ ∈ Inertia K ι n, σ z = z) →
      ∃ c : CellField K ι n, algebraMap (CellField K ι n) (Generic K ι n) c = z) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_density shape hk positive
    (fixed_dense (CellRing K ι n) (CellField K ι n) (Generic K ι n) base)

end ThreePlane.Place
