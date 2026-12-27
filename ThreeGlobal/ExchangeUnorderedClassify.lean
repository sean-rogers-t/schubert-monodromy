module

public import ThreeGlobal.ExchangeUnorderedExpand

/-!
# Recovery from a multiset with no orbit names

Two full towers have the same multiset of valencies precisely when
there exists a bijection identifying the pair partitions. The order
of the permutation image then distinguishes every tower.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Equiv Unordered

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {xs ys : List (ℕ × ℕ)}

theorem Tower.unordered_iff (a : Tower π xs) (b : Tower ρ ys) :
    (↑(towerCounts xs) : Multiset ℕ) = ↑(towerCounts ys) ↔ ∃ f, PairData π ρ f :=
  (iff_expand a.parameters b.parameters).trans (a.pairData_iff b).symm

theorem Tower.unordered_order (a : Tower π xs) (b : Tower ρ ys) :
    ((↑(towerCounts xs) : Multiset ℕ) = ↑(towerCounts ys) ∧ imageOrder π = imageOrder ρ) ↔
      ∃ e, SameAction π ρ e := by
  rw [a.unordered_iff b,a.full.same_iff_pairs_order b.full]

theorem Tower.unordered_alternatives (a : Tower π xs) :
    Alternative π ys ↔ (∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
      (↑(towerCounts ys) : Multiset ℕ) = ↑(towerCounts xs) := by
  rw [a.alternative_iff]
  constructor
  · intro h
    have valid := (expandSix_parameters xs).mpr a.parameters
    rw [← h] at valid
    have hy := (expandSix_parameters ys).mp valid
    exact ⟨hy,(iff_expand hy a.parameters).mpr h⟩
  exact fun ⟨hy,h⟩ => (iff_expand hy a.parameters).mp h

theorem Tower.unordered_count (a : Tower π xs) :
    Nat.card {ys // (∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
        (↑(towerCounts ys) : Multiset ℕ) = ↑(towerCounts xs)} =
      2 ^ ambiguityCount (expandSix xs) := by
  let e := (Equiv.refl (List (ℕ × ℕ))).subtypeEquiv
    (p := Alternative π) (q := fun ys => Valid ys ∧ bag ys = bag xs)
    (fun _ => a.unordered_alternatives)
  exact (Nat.card_congr e).symm.trans a.alternative_count

end ThreePlane.Exchange.Wreath
