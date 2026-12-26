module

public import ThreeGlobal.Conclusion
public import ThreeGlobal.Fixed
public import ThreeGlobal.Infinity

/-!
# The remaining base-field input

For algebraically closed constants in characteristic zero we reduce the
fixed-field premise to an estimate at infinity. The affine divisors,
the mixed derivative argument, and the implication from that estimate
are proved. The existence of the scaling data remains a hypothesis.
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

/-- Only the estimate at infinity is an additional hypothesis here.
Both actions are those of the original Schubert incidence problem. -/
theorem symmetric_of_infinity {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (test : InfinityTest K ↥(strictIndices ι n) (Generic K ι n)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  classical
  exact symmetric_of_fixed_field shape hk positive
    (fixed_of_infinity K ↥(strictIndices ι n) (CellField K ι n) (Generic K ι n) test)

end ThreePlane.Place
