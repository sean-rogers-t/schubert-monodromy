module

public import Schubert.PieriExchange

@[expose] public section

/-! # Distinct Pieri paths away from the boundary

For every cut separating the exchanged labels, the two column counts
change by minus one and plus one. If sorting hid this change, the
original first count would have to equal the second plus one. The
middle label makes this impossible at both adjacent cuts.
-/

noncomputable section
namespace Schubert.Pieri
open Finset

variable {n k m : ℕ} {a : Fin n → ℕ}

private theorem cut_insert {s : Finset (Fin n)} {i : Fin n} (ni : i ∉ s) (t : Fin (n+1)) :
    cut (insert i s) t = cut s t + if i.val < t.val then 1 else 0 := by
  unfold cut
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [ni])]
  · rw [add_zero]

namespace Columns.Switch

variable {C : Columns k m a} {b c : Fin m} {i l j : Fin n} (h : C.Switch b c i l j)

theorem changed (t : Fin (n+1)) (it : i.val < t.val) (tj : t.val ≤ j.val) :
    C.profile t b = h.exchange.profile t b + 1 ∧
    h.exchange.profile t c = C.profile t c + 1 := by
  obtain ⟨ib,ic⟩ := mem_sdiff.mp h.left
  obtain ⟨jc,jb⟩ := mem_sdiff.mp h.right
  have ntj := Nat.not_lt.mpr tj
  simp only [profile,exchange,swapped,ite_true,ite_eq_right h.ne.symm]
  constructor
  · rw [cut_insert (by simp [jb]),ite_eq_right ntj,add_zero]
    conv_lhs => rw [← insert_erase ib,cut_insert (notMem_erase _ _),ite_eq_left it]
  · rw [cut_insert (by simp [ic]),ite_eq_left it]
    conv_rhs => rw [← insert_erase jc,cut_insert (notMem_erase _ _),ite_eq_right ntj,add_zero]

theorem hidden (eq : C.path = h.exchange.path)
    (t : Fin (n+1)) (it : i.val < t.val) (tj : t.val ≤ j.val) :
    C.profile t b = C.profile t c + 1 := by
  let score (x : ℕ) := if x = C.profile t b then 1 else 0
  have same : ∑ d, score (C.profile t d) = ∑ d, score (h.exchange.profile t d) := by
    rw [← sorted_sum (C.profile t) score,← sorted_sum (h.exchange.profile t) score]
    change ∑ d, score (C.path.height t d) = ∑ d, score (h.exchange.path.height t d)
    rw [eq]
  have pair := (sum_pair_iff h.ne (f:=fun d => score (C.profile t d))
    (g:=fun d => score (h.exchange.profile t d))
    (fun d db dc => by simp [profile,exchange,swapped,db,dc])).mp same
  obtain ⟨hb,hc⟩ := h.changed t it tj
  by_contra ne
  have nb : h.exchange.profile t b ≠ C.profile t b := by omega
  have nc : h.exchange.profile t c ≠ C.profile t b := by omega
  simp [score,nb,nc] at pair

theorem distinct : C.path ≠ h.exchange.path := by
  intro eq
  have hb := h.hidden eq l.castSucc h.il h.lj.le
  have ha := h.hidden eq l.succ (Nat.lt_succ_of_lt h.il) h.lj
  obtain ⟨lc,lb⟩ := mem_sdiff.mp h.middle
  simp only [profile,cut_succ,ite_eq_right lb,ite_eq_left lc] at ha
  unfold profile at hb
  omega

end Columns.Switch
end Schubert.Pieri
