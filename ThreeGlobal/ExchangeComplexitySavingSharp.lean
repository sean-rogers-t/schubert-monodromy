module

public import ThreeGlobal.ExchangeComplexitySavingOrder
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Comparison with separate per-jump maxima

The best a distinct rows can be listed in order of their original
indices. The j-th such index lies between j and k-a+j inclusive, so
the separate row maxima always dominate the joint bound.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ} {z : VectorZ ι n}

theorem maximizing (v : Fin k → ℕ) (ha : a ≤ k) :
    ∃ f : Fin a → Fin k, StrictMono f ∧ cap v a = ∑ j, weight v (f j) := by
  obtain ⟨g,e⟩ := prefix_rows v ha
  let σ := Tuple.sort g
  have inj : Function.Injective (g ∘ σ) := g.injective.comp σ.injective
  refine ⟨g ∘ σ,?_,(cap_eq v ha).trans (e.trans ?_)⟩
  · intro i j h
    exact lt_of_le_of_ne (Tuple.monotone_sort g h.le) (fun q => h.ne (inj q))
  exact (Equiv.sum_comp σ (fun j => weight v (g j))).symm

theorem window {f : Fin a → Fin k} (h : StrictMono f) (j : Fin a) :
    j.val ≤ (f j).val ∧ (f j).val ≤ k-a+j.val := by
  cases a with
  | zero => exact Fin.elim0 j
  | succ a =>
    constructor
    · induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have q : (f i.castSucc).val < (f i.succ).val := h Fin.castSucc_lt_succ
        simp only [Fin.val_castSucc,Fin.val_succ] at *
        omega
    induction j using Fin.reverseInduction with
    | last =>
      have q := (f (Fin.last a)).isLt
      rw [Fin.val_last]
      omega
    | cast i ih =>
      have q : (f i.castSucc).val < (f i.succ).val := h Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega

theorem discount_le (v : Fin k → ℕ) (ha : a ≤ k) :
    discount v a ≤ ∑ j, rebate v a j := by
  obtain ⟨f,mono,eq⟩ := maximizing v ha
  rw [discount,eq,Nat.sub_le_iff_le_add,offset,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨lo,hi⟩ := window mono j
  have pick : v (f j) - (k-a+j.val-(f j).val) ≤ rebate v a j := by
    apply le_trans _ (Finset.le_sup (f := fun q : Fin k =>
      if j.val ≤ q.val then v q - (k-a+j.val-q.val) else 0) (Finset.mem_univ (f j)))
    rw [ite_eq_left lo]
  unfold weight
  omega

theorem total_le [Fintype ι] (p : ι → Fin k → ℕ) (ha : a ≤ k) :
    total p a ≤ saving p a :=
  Finset.sum_le_sum fun i _ => discount_le (p i) ha

end ThreePlane.Compute.LR.Separation.Saving
