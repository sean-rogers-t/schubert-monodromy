module

public import Schubert.DenseFrame
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

@[expose] public section

/-! # Generic frames have independent columns

One upper row and any selection of as many lower rows as tail columns
give a square minor. Its entries are distinct members of the target tuple,
so its determinant is nonzero at every algebraically independent target.
This includes the one-column frames of maximal conditions.
-/

noncomputable section
namespace Schubert.FrameMap
open MvPolynomial Matrix FrameInputs

variable {k K J : Type*} [Field k] [Field K] [Algebra k K]

/-- The generic determinant stays nonzero in an independent square array. -/
theorem independent_det [Fintype J] [DecidableEq J] (M : Matrix J J K)
    (h : AlgebraicIndependent k (fun p : J × J => M p.1 p.2)) :
    M.det ≠ 0 := by
  intro hzero
  apply det_mvPolynomialX_ne_zero J k
  apply h.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval, hzero]

variable {α β ι : Type*} [Fintype β] {a : ι → ℕ}

private def loc (r : α) (i : ι) (s : Fin (Fintype.card β - a i) ↪ β) :
    Option (Fin (Fintype.card β - a i)) × Option (Fin (Fintype.card β - a i)) →
      TgtIdx α β a
  | (none, none) => .inr (.inl (i,r))
  | (none, some j) => .inr (.inr (.inl ⟨i,r,j⟩))
  | (some q, none) => .inl (i,s q)
  | (some q, some j) => .inr (.inr (.inr ⟨i,s q,j⟩))

private theorem loc_inj (r : α) (i : ι) (s : Fin (Fintype.card β - a i) ↪ β) :
    Function.Injective (loc (a := a) r i s) := by
  rintro ⟨(_|q), (_|j)⟩ ⟨(_|u), (_|v)⟩ h <;> simp_all [loc]

private def vec {d : ℕ} (u : K × (Fin d → K)) : Option (Fin d) → K
  | none => u.1
  | some j => u.2 j

private def project {d : ℕ} (r : α) (s : Fin d ↪ β)
    (x : (α → K) × (β → K)) : Option (Fin d) → K
  | none => x.1 r
  | some q => x.2 (s q)

private theorem minor_mul (r : α) (i : ι) (s : Fin (Fintype.card β - a i) ↪ β)
    (y : Target K α β (fun l => Fintype.card β - a l))
    (u : K × (Fin (Fintype.card β - a i) → K)) :
    (Matrix.of fun p q => tEquiv (a := a) y (loc (a := a) r i s (p,q))) *ᵥ vec u =
      project r s (frame y i u) := by
  rcases u with ⟨c,t⟩
  funext p
  rw [mulVec, dotProduct, Fintype.sum_option, frame_apply]
  cases p with
  | none =>
      change y.2.1 i r * c + (∑ j, y.2.2.1 i r j * t j) = c * y.2.1 i r + _
      rw [mul_comm _ c]
      rfl
  | some q =>
      change y.1 i (s q) * c + (∑ j, y.2.2.2 i (s q) j * t j) = c * y.1 i (s q) + _
      rw [mul_comm _ c]
      rfl

/-- No auxiliary rank or openness hypothesis is needed on an independent target. -/
theorem generic_frame_injective [Fintype α] (hk : 0 < Fintype.card α)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) (i : ι) :
    Function.Injective (frame y i) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hk
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Fintype.card β - a i)) ≤ Fintype.card β by
      rw [Fintype.card_fin]; exact Nat.sub_le _ _)
  let M := Matrix.of fun p q => tEquiv (a := a) y (loc (a := a) r i s (p,q))
  have hdet := independent_det M (hy.comp _ (loc_inj (a:=a) r i s))
  have hM := Matrix.mulVec_injective_of_det_ne_zero hdet
  intro x x' eq
  have ev : vec x = vec x' := by
    apply hM
    dsimp only [M]
    rw [minor_mul r i s y, minor_mul r i s y, eq]
  exact Prod.ext (congrFun ev none) (funext fun j => congrFun ev (some j))

end Schubert.FrameMap
