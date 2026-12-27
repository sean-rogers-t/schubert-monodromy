module

public import ThreeGlobal.ExchangeDecodeList
public import ThreeGlobal.ExchangeDecodeDegree

/-!
# The arithmetic invariant of a full tower

A list of off-diagonal counts in the prescribed order determines the
list of levels and hence the permutation action up to relabeling.
The identification of the counts with geometric distances is a
separate input.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {xs ys : List (ℕ × ℕ)} {cs : List ℕ}

theorem Tower.decodeCounts (t : Tower π xs) :
    Wreath.decodeCounts (towerCounts xs) = some xs :=
  decodeCounts_towerCounts t.parameters

theorem Tower.card_of_counts (t : Tower π xs) :
    Nat.card Ω = (towerCounts xs).sum + 1 :=
  t.degree.trans (towerCounts_sum t.parameters).symm

/-- Equality of the ordered counts is equivalent to equality of
the permutation images after relabeling the points. -/
theorem Tower.counts_classify (a : Tower π xs) (b : Tower ρ ys) :
    towerCounts xs = towerCounts ys ↔ ∃ f, SameAction π ρ f := by
  rw [← a.classifies b]
  exact ⟨towerCounts_injective a.parameters b.parameters,congrArg _⟩

/-- Rejection means that no full tower of subset actions has these counts. -/
theorem decodeCounts_eq_none_iff_no_tower :
    decodeCounts cs = none ↔
      ¬ ∃ (G Ω : Type) (_ : Group G) (π : G →* Perm Ω) (xs : List (ℕ × ℕ)),
        Tower π xs ∧ towerCounts xs = cs := by
  rw [decodeCounts_eq_none_iff]
  constructor
  · rintro no ⟨_,_,_,_,xs,t,eq⟩
    exact no ⟨xs,t.parameters,eq⟩
  rintro no ⟨xs,hx,eq⟩
  obtain ⟨G,Ω,g,π,t⟩ := tower_exists xs hx
  exact no ⟨G,Ω,g,π,xs,t,eq⟩

end ThreePlane.Exchange.Wreath
