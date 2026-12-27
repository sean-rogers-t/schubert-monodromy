module

public import ThreeGlobal.ExchangeIntervalQuadratic
public import ThreeGlobal.ExchangeNormalBoundQuotient

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module
open ThreePlane.Exchange.Wreath.Intervals

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))


variable {xs : List (ℕ × ℕ)} {M : IntermediateField (CellField K ι n) (Generic K ι n)}

include s

/-- A Galois subextension of the field of one solution is at most quadratic. -/
theorem solution_galois_iff (l : M ≤ solutionField P) :
    IsGalois (CellField K ι n) M ↔ M = ⊥ ∨ finrank (CellField K ι n) M = 2 := by
  constructor
  · intro gal
    obtain ⟨xs,t,_,_⟩ := arithmetic_of_shape s (K := K)
      (Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
    rw [solutionField_eq] at l
    rw [← IntermediateField.finrank_eq_one_iff,
      IntermediateField.finrank_eq_fixingSubgroup_index (Generic K ι n)]
    exact (t.normal_index P M.fixingSubgroup (field_le (point_open P) l)
      (IsGalois.fixingSubgroup_normal_of_isGalois M)).imp_right And.left
  intro g
  apply solution_galois_small s P l
  rw [← IntermediateField.finrank_eq_one_iff] at g
  omega

/-- This is a statement about the outermost level of the full tower.
The field may be the whole solution field in degree two. -/
theorem solution_galois (dec : decodeCounts (flagCounts s P) = some xs) :
    (∃! M, M ≤ solutionField P ∧ M ≠ ⊥ ∧ IsGalois (CellField K ι n) M) ↔
      xs.getLast? = some (2,1) := by
  rw [← solution_quadratic s P dec]
  constructor
  · rintro ⟨M,⟨l,ne,g⟩,_⟩
    exact ⟨M,l,((solution_galois_iff s P l).mp g).resolve_left ne⟩
  rintro ⟨M,l,d⟩
  refine ⟨M,⟨l,?_,(solution_galois_iff s P l).mpr (.inr d)⟩,?_⟩
  · intro eq
    rw [eq,IntermediateField.finrank_bot] at d
    contradiction
  rintro N ⟨h,ne,g⟩
  exact solution_unique s P h l ((((solution_galois_iff s P h).mp g).resolve_left ne).trans d.symm)

end ThreePlane.Place
