module

public import Schubert.BKPPrefix
public import Schubert.BKPPair
public import Schubert.BKPReorder
public import Schubert.BKPSurplus
public import Schubert.BKPEqual

/-! # Balancing two parts weakly increases the genus -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}
variable {p q : ℕ}

/-- The unique initial mark excluded from propagation is in the first row. -/
theorem U_pair (hk : 2 ≤ k) (hpq : q ≤ p) (hm : p < m) (y : Shape k m) :
    H 1 (pair hk hpq hm) y - U (pair hk hpq hm) y =
      if taller hk hpq hm = y then 1 else 0 := by
  let z : Fin k := ⟨0,by omega⟩
  have bx := pair_box hk hpq hm
  simp only [U,H,Matrix.of_apply]
  by_cases eq : taller hk hpq hm = y
  · subst y
    rw [ite_eq_left bx.step,bx.weight]
    have no : ¬ ∃ a : Fin k, (a.val : ℤ) < 0 ∧ (pair hk hpq hm).val a < m := by
      rintro ⟨i,lt,_⟩
      omega
    simp [flagWeight,no]
  rw [ite_eq_right eq]
  split
  next h =>
    obtain ⟨i,bi⟩ := Local.box_of_step h
    have ne : i ≠ z := by
      rintro rfl
      exact eq (bx.right_unique bi)
    have inc : (z.val : ℤ) < i.val := by
      have : i.val ≠ z.val := fun e => ne (Fin.ext e)
      simp only [z] at *
      omega
    have full : (pair hk hpq hm).val z < m := by simpa [pair,twoRows,z] using hm
    rw [bi.weight,flagWeight,ite_eq_left (by exact ⟨z,inc,full⟩)]
    simp
  simp

theorem transfer (hk : 2 ≤ k) (hq : 0 < q) (hpq : q ≤ p) (hm : p < m)
    (c : Fin s → ℕ) :
    BGen.g k m (two p q c) - BGen.g k m (two (p+1) (q-1) c) =
      gain c (pair hk hpq hm) (rect k m) := by
  let := (⟨by omega⟩ : NeZero k)
  have expansion (a b : ℕ) := prefix_eq k m (two a b c) a b c
    (by simp [two]) (by simp [two]) (by simp [two])
  have hd := diff_apply (M:=defectTotal c) (y:=rect k m) (pair_H hk hq hpq hm)
  have he := diff_apply (M:=product c) (y:=rect k m) (pair_E hk hq hpq hm)
  have hu := diff_apply (M:=product c) (y:=rect k m) (U_pair hk hpq hm)
  rw [defectTotal,Matrix.sub_apply] at hd
  rw [expansion,expansion,gain_end]
  simp only [defectTotal]
  omega

theorem transfer_strict (hk : 2 ≤ k) (hq : 0 < q) (hpq : q ≤ p) (hm : p < m)
    (c : Fin s → ℕ) :
    BGen.g k m (two (p+1) (q-1) c) < BGen.g k m (two p q c) ↔
      Witness c (pair hk hpq hm) (rect k m) := by
  rw [← sub_pos,transfer hk hq hpq hm,gain_positive]

end Schubert.KP
