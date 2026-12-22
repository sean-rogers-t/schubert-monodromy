module

public import Schubert.Discriminant
import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Relations on the universal augmented matrix

The two groups of columns encode the marked linear relation and the
equations for its coefficient vectors. This holds over any commutative
algebra of the coefficient field. Over a domain a nonzero such relation
annihilates the determinant, even when none of its entries is a unit.
-/

namespace Schubert.Augmented
open Framed MvPolynomial Matrix

variable {α β ι δ : Type*} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ}

/-- A relation after substitution into the universal matrix is equivalent
to the mark equations together with the coefficient equations. -/
theorem universal_left_iff (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]
    (e : (ι × β) ≃ Out α β ι a) (A : Labels α β ι δ a → R) (w : Matrix ι β R) :
    (fun p : ι × β ↦ w p.1 p.2) ᵥ* (aeval A).mapMatrix (universalMatrix k δ e) = 0 ↔
      (Matrix.of fun t i ↦ A (.inl (.inl (t, i)))) * w = 0 ∧
      ∀ i (h : Fin (Fintype.card β - a i)),
        (fun r ↦ A (.inl (.inr (⟨i, h⟩, r)))) ⬝ᵥ (fun r ↦ w i r) = 0 := by
  let U := (aeval A).mapMatrix (universalMatrix k δ e)
  let x := fun p : ι × β ↦ w p.1 p.2
  have left (i : ι) (r : β) (t : α) (q : β) :
      U (i, r) (e.symm (.inl (t, q))) =
        if r = q then A (.inl (.inl (t, i))) else 0 := by
    by_cases hr : r = q <;> simp [U, universalMatrix, hr]
  have right (j : ι) (r : β) (i : ι) (h : Fin (Fintype.card β - a i)) :
      U (j, r) (e.symm (.inr ⟨i, h⟩)) =
        if j = i then A (.inl (.inr (⟨i, h⟩, r))) else 0 := by
    by_cases hj : j = i <;> simp [U, universalMatrix, hj]
  have marks (t : α) (q : β) :
      (x ᵥ* U) (e.symm (.inl (t, q))) =
        ((Matrix.of fun t i ↦ A (.inl (.inl (t, i)))) * w) t q := by
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, left, Matrix.mul_apply, Matrix.of_apply]
    simp [x, mul_ite, mul_comm]
  have rows (i : ι) (h : Fin (Fintype.card β - a i)) :
      (x ᵥ* U) (e.symm (.inr ⟨i, h⟩)) =
        (fun r ↦ A (.inl (.inr (⟨i, h⟩, r)))) ⬝ᵥ (fun r ↦ w i r) := by
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, right]
    rw [Finset.sum_eq_single i]
    · simp [x, mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  constructor
  · intro rel
    change x ᵥ* U = 0 at rel
    constructor
    · apply Matrix.ext
      intro t q
      rw [← marks, rel]
      rfl
    · intro i h
      rw [← rows, rel]
      rfl
  · rintro ⟨hm, hr⟩
    change x ᵥ* U = 0
    funext j
    obtain ⟨z, rfl⟩ := e.symm.surjective j
    rcases z with ⟨t, q⟩ | ⟨i, h⟩
    · rw [marks, hm]
      rfl
    · rw [rows, hr]
      rfl

/-- A nonzero relation over a domain forces the augmented determinant to vanish. -/
theorem jacobian_zero (k : Type*) [Field k] {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    (e : (ι × β) ≃ Out α β ι a) (A : Labels α β ι δ a → R) (w : Matrix ι β R)
    (hw : w ≠ 0)
    (hmark : (Matrix.of fun t i ↦ A (.inl (.inl (t, i)))) * w = 0)
    (hrows : ∀ i (h : Fin (Fintype.card β - a i)),
      (fun r ↦ A (.inl (.inr (⟨i, h⟩, r)))) ⬝ᵥ (fun r ↦ w i r) = 0) :
    aeval A (jacobian k δ e) = 0 := by
  have rel := (universal_left_iff k e A w).mpr ⟨hmark, hrows⟩
  have nonzero : ∃ i r, w i r ≠ 0 := by
    by_contra none
    exact hw (Matrix.ext fun i r ↦ Classical.byContradiction fun h ↦ none ⟨i, r, h⟩)
  obtain ⟨i, r, hir⟩ := nonzero
  rw [jacobian, AlgHom.map_det, ← Matrix.det_transpose]
  rw [← Matrix.mulVec_transpose] at rel
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors rel
    (i := (i, r)) (mem_nonZeroDivisors_of_ne_zero hir)

end Schubert.Augmented
