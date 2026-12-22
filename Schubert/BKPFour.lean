module

public import Schubert.BKPChoice

@[expose] public section

/-! # Two remaining strips in a two-row rectangle

The last strip forces the first row of its starting shape to be full.
A transition ending at any shape with full first row has zero loss
in this rectangle. Both possible positions for a loss therefore vanish.
-/

noncomputable section
namespace Schubert.KP
open Presentation Finset Local
open scoped Classical

variable {m : ℕ}

private theorem no_mark {y : Shape 2 m} (full : y.val 0 = m) (x : Shape 2 m) :
    U x y = 0 := by
  rw [U_target]
  split
  next h =>
    obtain ⟨i,b⟩ := box_of_step h
    rw [b.weight,flagWeight]
    apply ite_eq_right
    rintro ⟨j,lt,small⟩
    have e : j = 0 := by omega
    rw [e,full] at small
    exact lt_irrefl _ small
  rfl

/-- At most two rows can grow. When both grow, the marked bottom row
accounts for the entire excess, and the final shape admits no mark. -/
theorem loss_full_two (p : ℕ) (x y : Shape 2 m) (full : y.val 0 = m) :
    loss p x y = 0 := by
  refine le_antisymm ?_ (defect_nonneg p x y)
  have back_zero : (H p * U : Mat 2 m) x y = 0 := by
    simp [Matrix.mul_apply,no_mark full]
  change (E p + H p * U - U * H p : Mat 2 m) x y ≤ 0
  rw [Matrix.sub_apply,Matrix.add_apply,back_zero,add_zero,sub_nonpos,U_front]
  have pos (z : Shape 2 m) : 0 ≤ flagWeight x (wt x z) := by
    unfold flagWeight
    split <;> omega
  rw [E,Matrix.of_apply]
  split
  next h =>
    have ready : Ready p x y := ⟨h.1,h.2.2⟩
    rw [front_sum ready (flagWeight x),(horizontal_rows h.2.1).1]
    have nonneg (i : Fin 2) : 0 ≤ flagWeight x i.val := by
      unfold flagWeight
      split <;> omega
    by_cases all : rows x y = univ
    · have short := (mem_filter.mp (show (0 : Fin 2) ∈ rows x y by simp [all])).2
      have mark : flagWeight x (1 : Fin 2).val = 1 := by
        rw [flagWeight,ite_eq_left]
        exact ⟨0,by decide,short.trans_eq full⟩
      rw [all,Fin.sum_univ_two,mark,card_univ,Fintype.card_fin]
      have := nonneg 0
      omega
    have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,all⟩)
    rw [card_univ,Fintype.card_fin] at small
    exact le_trans (by omega) (sum_nonneg (fun i _ => nonneg i))
  exact sum_nonneg fun z _ => pos z

private theorem full_of_last {p : ℕ} {z : Shape 2 m} (h : Step p z (rect 2 m)) :
    z.val 0 = m :=
  le_antisymm (z.property.2 0) (h.2.1 0 1 (by decide))

/-- The gain vanishes for any starting shape and two remaining strips. -/
theorem gain_two (c : Fin 2 → ℕ) (x : Shape 2 m) : gain c x (rect 2 m) = 0 := by
  simp only [gain,product_succ,product_zero,mul_one,mul_zero,add_zero,Matrix.add_apply,
    Matrix.mul_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : ℤ))
  · apply sum_eq_zero
    intro z _
    rw [H,Matrix.of_apply]
    split
    next h => rw [loss_full_two _ _ _ (full_of_last h),zero_mul]
    rw [mul_zero]
  apply sum_eq_zero
  intro z _
  rw [loss_full_two _ _ _ rfl,mul_zero]

private theorem last_unique {p : ℕ} {z w : Shape 2 m}
    (h : Step p z (rect 2 m)) (g : Step p w (rect 2 m)) : z = w := by
  have a := full_of_last h
  have b := full_of_last g
  have e := h.2.2
  have f := g.2.2
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at e f
  apply Subtype.ext
  funext i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega

/-- The last strip determines the intermediate shape, so the path
count in a two-row rectangle cannot exceed one. -/
theorem product_two_le_one (c : Fin 2 → ℕ) (x : Shape 2 m) :
    product c x (rect 2 m) ≤ 1 := by
  rw [product_succ,product_succ,product_zero,mul_one,Matrix.mul_apply]
  by_cases h : ∃ z, Step (c 1) z (rect 2 m)
  · obtain ⟨w,hw⟩ := h
    rw [sum_eq_single w]
    · simp only [H,Matrix.of_apply]
      split_ifs <;> omega
    · intro z _ ne
      have no : ¬Step (c 1) z (rect 2 m) :=
        fun hz => ne (last_unique hz hw)
      simp [H,no]
    simp
  push Not at h
  simp [H,h]

theorem four {m x y : ℕ} (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin 2 → ℕ) (tot : x+y+(∑ i, c i) = 2*m) :
    let z := pair (k:=2) (by omega) (show y ≤ x-1 by omega) (show x-1 < m by omega)
    gain c z (rect 2 m) = 0 ∧
    product c (taller (k:=2) (by omega) (show y ≤ x-1 by omega) (show x-1 < m by omega))
      (rect 2 m) ≤ 1 :=
  ⟨gain_two c _,product_two_le_one c _⟩

end Schubert.KP
