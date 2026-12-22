module

public import Schubert.BKPFormula

/-! # The effect of two initial strips on a genus number -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

theorem E_first (p : ℕ) (x : Shape k m) : E p (empty k m) x = 0 := by
  simp only [E,Matrix.of_apply]
  split
  next h =>
    obtain ⟨j,lt⟩ : ∃ j, 0 < x.val j := by
      by_contra! hh
      have z : x.val = (empty k m).val := funext fun i => Nat.eq_zero_of_le_zero (hh i)
      have bad := h.2.2
      rw [z] at bad
      omega
    have only (i : Fin k) (u : 0 < x.val i) : i.val = 0 := by
      by_contra e
      exact u.not_ge (h.2.1 ⟨0, by omega⟩ i (by exact Nat.pos_of_ne_zero e))
    have r : rows (empty k m) x = {j} := by
      apply Finset.ext
      intro i
      rw [rows,Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ i)]
      change 0 < x.val i ↔ i = j
      exact ⟨fun a => Fin.ext ((only i a).trans (only j lt).symm),fun e => e.symm ▸ lt⟩
    simp [r]
  rfl

theorem E_start (p : ℕ) (M : Mat k m) (y : Shape k m) :
    (E p * M : Mat k m) (empty k m) y = 0 := by simp [Matrix.mul_apply,E_first]

def defectTotal (c : Fin s → ℕ) : Mat k m := excess c - H 1 * product c

theorem genus_entry (k m : ℕ) [NeZero k] (c : Fin s → ℕ) :
    BGen.g k m c = 1 + defectTotal c (empty k m) (rect k m) := by
  rw [paths_genus,weighted_eq,defectTotal,Matrix.sub_apply,extra]
  abel

theorem defect_succ (b : Fin (s+1) → ℕ) :
    (defectTotal b : Mat k m) = E (b 0) * product (fun j : Fin s => b j.succ)
      + H (b 0) * defectTotal (fun j : Fin s => b j.succ) := by
  rw [defectTotal,excess,product_succ,defectTotal,← mul_assoc (H 1),commute]
  dsimp only
  rw [mul_assoc,mul_sub,add_sub_assoc]

theorem prefix_eq (k m : ℕ) [NeZero k] (b : Fin (s+2) → ℕ)
    (p q : ℕ) (c : Fin s → ℕ)
    (hp : b 0 = p) (hq : b (Fin.succ 0) = q) (hc : (fun j : Fin s => b j.succ.succ) = c) :
    BGen.g k m b =
      1 + ((H p * E q) * product c : Mat k m) (empty k m) (rect k m)
        + ((H p * H q) * defectTotal c : Mat k m) (empty k m) (rect k m) := by
  rw [genus_entry,defect_succ,Matrix.add_apply,E_start,zero_add,defect_succ]
  simp only [hp,hq,hc,mul_add,Matrix.add_apply,mul_assoc,add_assoc]

theorem diff_apply {A B M : Mat k m} {x y z : Shape k m}
    (eq : ∀ l, A x l - B x l = if z = l then 1 else 0) :
    (A * M) x y - (B * M) x y = M z y := by
  rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
  simp [← sub_mul, eq]

end Schubert.KP
