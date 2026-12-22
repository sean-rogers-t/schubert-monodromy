module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Clearing a pivot block without division

Left multiplication by the adjugate produces a scalar identity on the pivot
columns. It preserves the row equations on a common kernel vector and fixes
the entire matrix at any specialization where the pivot block is the identity.
-/

noncomputable section
namespace Schubert.Param

open Matrix

variable {R K H β : Type*} [CommRing R] [CommRing K]

/-- The square submatrix in the prescribed columns. -/
def pivot (q : H → β) (N : Matrix H β R) : Matrix H H R :=
  Matrix.of fun i j ↦ N i (q j)

variable [Fintype H] [DecidableEq H]

def den (q : H → β) (N : Matrix H β R) : R := (pivot q N).det

def cleared (q : H → β) (N : Matrix H β R) : Matrix H β R :=
  (pivot q N).adjugate * N

theorem cleared_pivot (q : H → β) (N : Matrix H β R) (h j : H) :
    cleared q N h (q j) = if h = j then den q N else 0 := by
  change ((pivot q N).adjugate * pivot q N) h j = _
  rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [mul_ite, den]

theorem cleared_zero [Fintype β] (q : H → β) (N : Matrix H β R) (w : β → R)
    (hw : ∀ h, (fun r ↦ N h r) ⬝ᵥ w = 0) (h : H) :
    (fun r ↦ cleared q N h r) ⬝ᵥ w = 0 := by
  have hz : N *ᵥ w = 0 := funext hw
  change (cleared q N *ᵥ w) h = 0
  rw [cleared, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  rfl

variable (E : R →+* K) (q : H → β) (N : Matrix H β R)
  (hp : ∀ h j, E (N h (q j)) = if h = j then 1 else 0)

include hp

theorem pivot_eval : E.mapMatrix (pivot q N) = 1 := by
  ext h j
  rw [Matrix.one_apply]
  exact hp h j

theorem den_eval : E (den q N) = 1 := by
  rw [den, RingHom.map_det, pivot_eval E q N hp, Matrix.det_one]

theorem cleared_eval (h : H) (r : β) : E (cleared q N h r) = E (N h r) := by
  change ((cleared q N).map E) h r = _
  rw [cleared, Matrix.map_mul, ← E.mapMatrix_apply, RingHom.map_adjugate,
    pivot_eval E q N hp, Matrix.adjugate_one, Matrix.one_mul]
  rfl

end Schubert.Param
