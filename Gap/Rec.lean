module

public import Schubert.BKPStrict

/-! # A recurrence for the singleton count minus first excess -/

@[expose] public section

noncomputable section
namespace Schubert.KP.Gap
open Local Finset Presentation
open scoped Classical

variable {k m s : ℕ}

def chi (x : Shape k m) (c : Fin s → ℕ) : ℤ :=
  (H 1 * product c : Mat k m) x (rect k m) - excess c x (rect k m)

/-- Commute the singleton past the first strip. An enlargement of this
first strip accounts for the remaining negative term. -/
theorem chi_step (x : Shape k m) (c : Fin (s+1) → ℕ) :
    let a := fun i : Fin s => c i.succ
    chi x c = (∑ y, H (c 0) x y * chi y a) - ∑ z, E (c 0) x z * product a z (rect k m) := by
  dsimp only
  rw [chi,product_succ,← mul_assoc,commute,mul_assoc,excess,Matrix.add_apply]
  simp only [chi,Matrix.mul_apply,mul_sub,sum_sub_distrib]
  omega

private theorem chi_empty (x : Shape k m) (c : Fin 0 → ℕ) :
    chi x c = if Step 1 x (rect k m) then 1 else 0 := by
  rw [chi,product_zero,mul_one,excess,Matrix.zero_apply,sub_zero,H,Matrix.of_apply]

theorem chi_zero (x : Shape k m) (c : Fin 0 → ℕ) : chi x c ≤ 1 := by
  rw [chi_empty]
  split <;> omega

theorem chi_zero_box (x w : Shape k m) (c : Fin 0 → ℕ) (i : Fin k) (h : Box x w i) :
    chi x c ≤ product c w (rect k m) := by
  rw [chi_empty,product_zero,Matrix.one_apply]
  split
  next st =>
    have eq : ∑ j, w.val j = ∑ j, (rect k m).val j := h.step.2.2.trans st.2.2.symm
    have le (j : Fin k) (_ : j ∈ univ) : w.val j ≤ (rect k m).val j := w.property.2 j
    have hw : w = rect k m :=
      Subtype.ext (funext fun j => (sum_eq_sum_iff_of_le le).mp eq j (mem_univ _))
    simp [hw]
  split <;> omega

end Schubert.KP.Gap
