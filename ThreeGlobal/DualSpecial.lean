module

public import ThreeGlobal.DualChart
public import Mathlib.RingTheory.Ideal.Height

/-!
# Duality at a specialization of the full flag cell

Precomposing evaluation by the chart involution pulls the defining
prime back by a ring equivalence. Thus the height is unchanged, and
the specialized frames retain the reversed pairing.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Bridge ThreePlane.Frame MvPolynomial

variable (K : Type*) [Field K] {L ι : Type*} [Field L] [Algebra K L] {n : ℕ}
    (x : ↥(strictIndices ι n) → L)

/-- Coordinates of the dual flag tuple over the given field. -/
def dualPoint : ↥(strictIndices ι n) → L :=
  fun t => aeval (R := K) x (chartEquiv K ι n (X t))

theorem aeval_dualPoint :
    aeval (R := K) (dualPoint K x) =
      (aeval (R := K) x).comp (chartEquiv K ι n).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro t
  rw [aeval_X]
  rfl

theorem aeval_dualPoint_apply (p : CellRing K ι n) :
    aeval (R := K) (dualPoint K x) p = aeval (R := K) x (chartEquiv K ι n p) := by
  rw [aeval_dualPoint]
  rfl

theorem dualPoint_dualPoint : dualPoint K (dualPoint K x) = x := by
  funext t
  rw [dualPoint, aeval_dualPoint_apply, chartEquiv_involutive, aeval_X]

theorem dualPoint_ker :
    (aeval (R := K) (dualPoint K x)).ker =
      (aeval (R := K) x).ker.comap (chartEquiv K ι n).toRingEquiv.toRingHom := by
  rw [aeval_dualPoint]
  rfl

theorem dualPoint_height :
    (aeval (R := K) (dualPoint K x)).ker.height = (aeval (R := K) x).ker.height := by
  rw [dualPoint_ker]
  exact RingEquiv.height_comap (chartEquiv K ι n).toRingEquiv (aeval (R := K) x).ker

theorem cellFrame_eq_aeval (i : ι) (j r : Fin n) :
    cellFrame (cellOver L x) i j r =
      aeval (R := K) x (cellMatrix (cellParameters K ι n) i r j) := by
  let f := (aeval (R := K) x).toRingHom
  have h : cellOver L x = f ∘ cellParameters K ι n := by
    funext t
    unfold cellOver cellParameters
    rw [Function.comp_apply]
    split
    · rw [Algebra.algebraMap_self_apply]
      exact (aeval_X _ _).symm
    · exact (map_zero f).symm
  rw [← cellMatrix_columns, h, ← cellMatrix_map]
  rfl

theorem dualPoint_pair (i : ι) (j l : Fin n) :
    (∑ r, cellFrame (cellOver L x) i j r *
      cellFrame (cellOver L (dualPoint K x)) i l r.rev) =
      if j = l.rev then 1 else 0 := by
  simp_rw [cellFrame_eq_aeval K, aeval_dualPoint_apply, ← map_mul]
  rw [← map_sum, chartEquiv_pair, apply_ite (aeval (R := K) x), map_one, map_zero]

end ThreePlane.Duality
