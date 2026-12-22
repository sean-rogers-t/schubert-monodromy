module

public import Schubert.Framed
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# A square matrix for the marked equations

A row variable is one coordinate of one coefficient vector. The first group
of output coordinates records the tensor sum, the second the equations
cutting out each frame space. The total weight makes the matrix square.
-/

namespace Schubert.Augmented

open Framed Matrix

variable {K α β ι : Type*} [Fintype β]

/-- Tensor coordinates followed by all the rows of the equation frames. -/
abbrev Out (α β ι : Type*) [Fintype β] (a : ι → ℕ) :=
  (α × β) ⊕ (Σ i : ι, Fin (Fintype.card β - a i))

theorem exists_equiv [Fintype α] [Fintype ι] (a : ι → ℕ)
    (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    Nonempty ((ι × β) ≃ Out α β ι a) := by
  apply Fintype.card_eq.mp
  simp only [Out, Fintype.card_prod, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [← total, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : ι, Fintype.card β := by simp
    _ = _ := Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_of_le (sizes i)).symm

variable [Field K] [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}
  (e : (ι × β) ≃ Out α β ι a) (v : ι → α → K) (N : Equations K ι β a)

/-- Square presentation in the raw mark and equation coordinates. -/
def matrix : Matrix (ι × β) (ι × β) K :=
  Matrix.of fun p j ↦ match e j with
    | .inl (t, q) => if p.2 = q then v p.1 t else 0
    | .inr ⟨l, h⟩ => if p.1 = l then N l (Pi.single p.2 1) h else 0

theorem entry_left (i : ι) (r : β) (t : α) (q : β) :
    matrix e v N (i, r) (e.symm (.inl (t, q))) = if r = q then v i t else 0 := by
  simp [matrix]

theorem entry_right (i : ι) (r : β) (l : ι) (h : Fin (Fintype.card β - a l)) :
    matrix e v N (i, r) (e.symm (.inr ⟨l, h⟩)) =
      if i = l then N l (Pi.single r 1) h else 0 := by
  simp [matrix]

variable [Fintype ι] (u : ι → β → K)

theorem vec_left (t : α) (q : β) :
    ((fun p : ι × β ↦ u p.1 p.2) ᵥ* matrix e v N) (e.symm (.inl (t, q))) =
      (∑ i, u i q • v i) t := by
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, entry_left, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp [mul_ite]

theorem vec_right (l : ι) (h : Fin (Fintype.card β - a l)) :
    ((fun p : ι × β ↦ u p.1 p.2) ᵥ* matrix e v N) (e.symm (.inr ⟨l, h⟩)) =
      N l (u l) h := by
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, entry_right]
  rw [Finset.sum_eq_single l]
  · have basis : ∑ r, u l r • (Pi.single r 1 : β → K) = u l := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [← basis]
    simp [Finset.sum_apply]
  · intro i _ hi
    simp [hi]
  · simp

/-- A left nullvector is exactly a tensor relation whose coefficients
satisfy their own frame equations. -/
theorem left_iff :
    (fun p : ι × β ↦ u p.1 p.2) ᵥ* matrix e v N = 0 ↔
      (∀ r, ∑ i, u i r • v i = 0) ∧ ∀ i, N i (u i) = 0 := by
  constructor
  · intro hx
    constructor
    · intro r
      funext t
      rw [← vec_left e v N u t r, hx]
      rfl
    · intro l
      funext h
      rw [← vec_right e v N u l h, hx]
      rfl
  · rintro ⟨hs, hn⟩
    funext j
    obtain ⟨z, rfl⟩ := e.symm.surjective j
    rcases z with ⟨t, q⟩ | ⟨l, h⟩
    · rw [vec_left, hs]
      rfl
    · rw [vec_right, hn]
      rfl

end Schubert.Augmented
