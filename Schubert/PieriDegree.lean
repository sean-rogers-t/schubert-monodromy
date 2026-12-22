module

public import Schubert.PieriBoundary
public import Schubert.PieriDistinct

@[expose] public section

/-! # Exactly one rectangular horizontal-strip path

The characterization holds for each possible ordering of the weights.
This statement concerns the number of paths, without assuming any
comparison to the number of geometric solutions.
-/

namespace Schubert.Pieri
open Finset

variable {n k m : ℕ} {a : Fin n → ℕ}

theorem classification (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m)
    (total : ∑ i, a i = k*m) :
    0 < degree k m a ∧ (degree k m a = 1 ↔ Boundary.Small k m a) := by
  have h := Columns.exists_path cap total
  refine ⟨Nat.card_pos,?_⟩
  rw [degree,Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨sub,_⟩
    by_contra large
    obtain ⟨C,b,c,i,l,j,sw⟩ := Columns.exists_switch pos cap total large
    exact sw.distinct (sub.elim _ _)
  · exact fun small => ⟨⟨fun P Q => P.unique Q small⟩,h⟩

theorem ordered_classification {ι : Type*} [Fintype ι] {a : ι → ℕ} (e : Fin n ≃ ι)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    0 < degree k m (a ∘ e) ∧ (degree k m (a ∘ e) = 1 ↔ Boundary.Small k m a) := by
  obtain ⟨hp,hc⟩ := classification (a:=a ∘ e) (fun i => pos _) (fun i => cap _)
    ((Equiv.sum_comp e a).trans total)
  refine ⟨hp,hc.trans ?_⟩
  have eq : (univ.filter fun i => (a ∘ e) i = m).card =
      (univ.filter fun i => a i = m).card := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp e (fun i => if a i = m then 1 else 0)
  rw [Boundary.Small,Boundary.Small,Fintype.card_congr e,eq]

end Schubert.Pieri
