module

public import Schubert.PieriBase

@[expose] public section

/-! # Uniqueness of a rectangular Pieri path at the numerical boundary

Either there are at most k+1 labels or at least k-1 labels occur
in every column. In either case two columns have at most one private
label each, so all intermediate heights differ by at most one.
Their sum and decreasing order then determine them uniquely.
-/

noncomputable section
namespace Schubert.Pieri.Path
open Finset

variable {n k m : ℕ} {a : Fin n → ℕ}

theorem near (P : Path k m a) (small : Boundary.Small k m a) (b c : Fin m) :
    (P.labels b \ P.labels c).card ≤ 1 := by
  have sd := card_sdiff_add_card_inter (P.labels b) (P.labels c)
  rw [P.labels_card] at sd
  rcases small with few | fixed
  · have le := card_le_univ (P.labels b ∪ P.labels c)
    have eq := card_union_add_card_inter (P.labels b) (P.labels c)
    rw [P.labels_card,P.labels_card] at eq
    omega
  · have sub : univ.filter (fun i => a i = m) ⊆ P.labels b ∩ P.labels c := by
      intro i hi
      exact mem_inter.mpr ⟨P.maximal_mem (mem_filter.mp hi).2 b,
        P.maximal_mem (mem_filter.mp hi).2 c⟩
    have := card_le_card sub
    omega

theorem spread (P : Path k m a) (small : Boundary.Small k m a)
    (t : Fin (n+1)) (b c : Fin m) : P.height t b ≤ P.height t c + 1 := by
  have sub : (P.labels b).filter (fun x => x.val < t.val) ⊆
      (P.labels c).filter (fun x => x.val < t.val) ∪ (P.labels b \ P.labels c) := by
    intro i hi
    by_cases h : i ∈ P.labels c
    · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp hi).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,h⟩)
  rw [← cut_labels,← cut_labels]
  exact le_trans (card_le_card sub) ((card_union_le _ _).trans
    (Nat.add_le_add_left (P.near small b c) _))

theorem height_le (P Q : Path k m a) (small : Boundary.Small k m a)
    (t : Fin (n+1)) (b : Fin m) : P.height t b ≤ Q.height t b := by
  by_contra! h
  have le (c : Fin m) : Q.height t c ≤ P.height t c := by
    rcases le_total c b with e | e
    · have u := Q.spread small t c b
      have v := P.partition t e
      omega
    · have u := P.spread small t b c
      have v := Q.partition t e
      omega
  have lt := sum_lt_sum (fun c _ => le c) ⟨b,mem_univ _,h⟩
  exact lt.ne (Q.sum_eq P t)

theorem unique (P Q : Path k m a) (small : Boundary.Small k m a) : P = Q :=
  Path.ext (funext fun t => funext fun b => le_antisymm
    (P.height_le Q small t b) (Q.height_le P small t b))

end Schubert.Pieri.Path
