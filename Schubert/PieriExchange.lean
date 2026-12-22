module

public import Schubert.PieriSort

@[expose] public section

/-! # An exchange of two labels with a third label strictly between

Choose two columns with two private labels each. The smaller of the
two first private labels lies strictly below two private labels in
the opposite column. Swapping it with the larger of those two leaves
a private label strictly between the exchanged labels.
-/

noncomputable section
namespace Schubert.Pieri
open Finset Cyclic

variable {n k m : ℕ} {a : Fin n → ℕ}

theorem sum_pair_iff {b c : Fin m} (ne : b ≠ c) {f g : Fin m → ℕ}
    (same : ∀ x, x ≠ b → x ≠ c → f x = g x) :
    (∑ x, f x) = ∑ x, g x ↔ f b + f c = g b + g c := by
  have eq : ∑ x ∈ (univ \ {b,c}), f x = ∑ x ∈ (univ \ {b,c}), g x := by
    apply sum_congr rfl
    intro x hx
    have h := (mem_sdiff.mp hx).2
    simp at h
    exact same _ h.1 h.2
  rw [← sum_sdiff (s₁:={b,c}) (subset_univ _),← sum_sdiff (f:=g) (subset_univ {b,c}),
    eq,Nat.add_left_cancel_iff,sum_pair ne,sum_pair ne]

private theorem ordered_pair {s : Finset (Fin n)} (h : 2 ≤ s.card) :
    ∃ i j, i ∈ s ∧ j ∈ s ∧ i < j := by
  obtain ⟨i,j,hi,hj,ne⟩ := one_lt_card_iff.mp h
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i,j,hi,hj,lt⟩
  · exact ⟨j,i,hj,hi,gt⟩

namespace Columns

structure Switch (C : Columns k m a) (b c : Fin m) (i l j : Fin n) : Prop where
  ne : b ≠ c
  left : i ∈ C.sets b \ C.sets c
  middle : l ∈ C.sets c \ C.sets b
  right : j ∈ C.sets c \ C.sets b
  il : i < l
  lj : l < j

theorem exists_switch (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m)
    (total : ∑ i, a i = k*m) (large : ¬ Boundary.Small k m a) :
    ∃ (C : Columns k m a) (b c : Fin m) (i l j : Fin n), C.Switch b c i l j := by
  obtain ⟨color,bal⟩ := balanced (Fin m) (k:=k) a (by simpa using cap) (by simpa using total)
  let C := fromColor color bal
  have many : k + 2 ≤ Fintype.card (Fin n) := by
    have h : ¬ Fintype.card (Fin n) ≤ k + 1 := fun le => large (.inl le)
    omega
  have few : (univ.filter fun i => a i = Fintype.card (Fin m)).card + 2 ≤ k := by
    have h : ¬ k ≤ (univ.filter fun i => a i = m).card + 1 := fun le => large (.inr le)
    rw [Fintype.card_fin]
    omega
  obtain ⟨b,c,ne,hb,hc⟩ := double_color color bal pos many few
  obtain ⟨i,I,hi,hI,iI⟩ := ordered_pair hb
  obtain ⟨j,J,hj,hJ,jJ⟩ := ordered_pair hc
  rcases lt_or_ge i j with lt | le
  · exact ⟨C,b,c,i,j,J,ne,hi,hj,hJ,lt,jJ⟩
  have ji : j < i := lt_of_le_of_ne le (fun e =>
    (mem_sdiff.mp hi).2 (e ▸ (mem_sdiff.mp hj).1))
  exact ⟨C,c,b,j,i,I,ne.symm,hj,hi,hI,ji,iI⟩

variable {C : Columns k m a} {b c : Fin m} {i l j : Fin n}

def swapped (C : Columns k m a) (b c : Fin m) (i j : Fin n) (x : Fin m) :=
  if x = b then insert j ((C.sets b).erase i) else
  if x = c then insert i ((C.sets c).erase j) else C.sets x

def Switch.exchange (h : C.Switch b c i l j) : Columns k m a where
  sets := swapped C b c i j
  size x := by
    obtain ⟨ib,ic⟩ := mem_sdiff.mp h.left
    obtain ⟨jc,jb⟩ := mem_sdiff.mp h.right
    unfold swapped
    split
    · rw [card_insert_of_notMem (by simp [jb]),card_erase_add_one ib,C.size]
    split
    · rw [card_insert_of_notMem (by simp [ic]),card_erase_add_one jc,C.size]
    · exact C.size _
  content r := by
    rw [← C.content]
    refine (sum_pair_iff h.ne (fun x xb xc => by simp [swapped,xb,xc])).mpr ?_
    obtain ⟨ib,ic⟩ := mem_sdiff.mp h.left
    obtain ⟨jc,jb⟩ := mem_sdiff.mp h.right
    have ij := (h.il.trans h.lj).ne
    by_cases ri : r = i
    · simp [swapped,h.ne.symm,ri,ij,ib,ic]
    by_cases rj : r = j
    · simp [swapped,h.ne.symm,rj,ij.symm,jc,jb]
    simp [swapped,h.ne.symm,ri,rj]

end Columns
end Schubert.Pieri
