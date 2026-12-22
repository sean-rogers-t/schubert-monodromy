module

public import Schubert.BKPRational

/-! # Balancing the largest and smallest positive parts -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

namespace Extremes
variable {p q : ℕ}

theorem room (q0 : 0 < q) (hk : 2 ≤ k) (hs : k ≤ s) (c : Fin s → ℕ)
    (lo : ∀ i, q ≤ c i) (hi : ∀ i, c i ≤ p)
    (tot : p+1+q+(∑ i,c i) = k*m) :
    m-(p+1) < load c (s+1-k) := by
  by_contra! le
  have first := Opening.load_one c (s+1-k) (by omega) (by omega) lo
  have upper := Opening.left_bound c (m:=p+1) (fun i => (hi i).trans_lt (by omega))
    (k-1) (by omega)
  rw [show s-(k-1) = s+1-k by omega,Nat.mul_add,Nat.mul_one] at upper
  have hp : p+q+1 ≤ m := by omega
  have other := Nat.mul_le_mul_left (k-1) hp
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.sub_mul k 1 m,one_mul] at other
  have hm := Nat.mul_le_mul_right m (show 1 ≤ k by omega)
  rw [one_mul] at hm
  have h := Nat.mul_le_mul_right q (show 1 ≤ k-1 by omega)
  rw [one_mul] at h
  omega

theorem positive (hk : 2 ≤ k) (hs : k ≤ s)
    (q0 : 0 < q) (qp : q ≤ p) (pm : p < m) (two' : k = 2 → p+1 < m ∧ 2 < s)
    (c : Fin s → ℕ) (ord : Monotone c) (lo : ∀ i, q ≤ c i) (hi : ∀ i, c i ≤ p)
    (tot : p+1+q+(∑ i,c i) = k*m) :
    0 < BGen.g k m (two p q c) := by
  have h := room q0 hk hs c lo hi tot
  have z := (large_load hk q0 (show q < p+1 by omega) pm c
    (fun i => q0.trans_le (lo i)) (fun i => (hi i).trans_lt pm) tot ord hs two' h).1
  have eq := transfer hk q0 qp pm c
  have hcap : ∀ i, two (p+1) (q-1) c i ≤ m := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [two] using pm
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [two]; omega
      | succ i => simpa [two] using (hi i).trans pm.le
  have area : (∑ i, two (p+1) (q-1) c i) + 1 = k*m := by
    simp only [two,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    omega
  have := BGen.g_nonneg (by omega) (by omega) _ hcap area
  omega

theorem positive_sorted (hk : 2 ≤ k) (hs : k ≤ s)
    (b : Fin (s+2) → ℕ) (pos : ∀ i, 0 < b i) (cap : ∀ i, b i < m)
    (tot : (∑ i,b i)+1=k*m) (hb : Monotone b)
    (two' : k = 2 → (∀ i, b i ≠ m-1) ∧ 2 < s) :
    0 < BGen.g k m b := by
  let := (⟨by omega⟩ : NeZero k)
  let q := b 0
  let p := b (Fin.last (s+1))
  let c (i : Fin s) := b i.castSucc.succ
  have perm : (List.ofFn b).Perm (List.ofFn (two p q c)) := by
    rw [List.ofFn_succ,List.ofFn_succ' (fun i : Fin (s+1) => b i.succ)]
    simp only [two,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero,Fin.succ_last,List.concat_eq_append]
    change (q :: (List.ofFn c ++ [p])).Perm (p :: q :: List.ofFn c)
    exact List.perm_append_comm (l₁:=q :: List.ofFn c) (l₂:=[p])
  rw [(Reduce.perm k m perm).1]
  refine positive hk hs (pos 0) (hb (Fin.zero_le _)) (cap _) ?_ c
    (fun _ _ h => hb (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr h)))
    (fun _ => hb (Fin.zero_le _)) (fun _ => hb (Fin.le_last _)) ?_
  · intro hk'
    obtain ⟨ne,hh⟩ := two' hk'
    refine ⟨?_,hh⟩
    have := ne (Fin.last (s+1))
    have := cap (Fin.last (s+1))
    omega
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc] at tot
  simp only [Fin.succ_last] at tot
  change b 0 + ((∑ i,c i) + b (Fin.last (s+1))) + 1 = k*m at tot
  omega

end Extremes
end Schubert.KP
