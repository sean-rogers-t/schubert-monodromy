module

public import Schubert.StaircaseSize

@[expose] public section

/-! # Saturated columns and the forbidden minor for a missing entry -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ} {C : Cells k m s}

theorem Valid.saturated (h : Valid a C) (total : ∑ i, a i = k*m) :
    (profile C).cells = C ∧ (∀ i, (C i).card = k + a i) ∧
      ∀ j, (profile C).width (Fin.last s) j = m := by
  let P := profile C
  have le (i : Fin s) : k + a i ≤ (P.cells i).card :=
    (h.1 i).trans (card_le_card (subset_profile C h.2 i))
  have eq : (∑ i, (k + a i)) = ∑ i, (P.cells i).card := by
    refine le_antisymm (sum_le_sum (fun i _ => le i)) ?_
    rw [P.sum_card,sum_add_distrib,total]
    simpa using P.area_bound (Fin.last s)
  have each (i : Fin s) : k + a i = (P.cells i).card :=
    (sum_eq_sum_iff_of_le (fun i _ => le i)).mp eq i (mem_univ _)
  have same : P.cells = C := funext fun i => (eq_of_subset_of_card_le
    (subset_profile C h.2 i) ((each i).symm.le.trans (h.1 i))).symm
  refine ⟨same,fun i => by rw [← same,each],?_⟩
  have full : (∑ j, P.width (Fin.last s) j) = ∑ _ : Fin k, m := by
    rw [P.sum_card,sum_add_distrib,total] at eq
    simpa [Track.area] using (Nat.add_left_cancel (show s*k + P.area (Fin.last s) = s*k + k*m
      from by simpa using eq.symm))
  exact fun j => (sum_eq_sum_iff_of_le (fun j _ => P.width_bound (Fin.last s) j)).mp full j
    (mem_univ _)

theorem Valid.card (h : Valid a C) (total : ∑ i, a i = k*m) (i : Fin s) :
    (C i).card = k + a i := (h.saturated total).2.1 i

theorem Valid.maximal (h : Valid a C) (total : ∑ i, a i = k*m)
    (i : Fin s) (r : Fin (k+m)) (hr : r ∉ C i) :
    Chain (Function.update C i (insert r (C i))) (k+1) := by
  by_contra no
  have v : Valid a (Function.update C i (insert r (C i))) := by
    refine ⟨fun j => ?_,no⟩
    by_cases e : j = i
    · subst j
      rw [Function.update_self,card_insert_of_notMem hr,h.card total]
      omega
    · rw [Function.update_of_ne e]
      exact h.1 j
  have := v.card total i
  rw [Function.update_self,card_insert_of_notMem hr,h.card total] at this
  omega

def Valid.toRows (h : Valid a C) (total : ∑ i, a i = k*m) : Rows k m a where
  width := (profile C).width
  bound := (profile C).width_bound
  empty := (profile C).width_start
  full := (h.saturated total).2.2
  anti := (profile C).width_anti
  step := (profile C).width_step
  interlace := (profile C).width_gap
  size i := by
    have e := (profile C).cells_card i
    rw [(h.saturated total).1,h.card total] at e
    unfold Track.area at e
    omega

end Schubert.Staircase
