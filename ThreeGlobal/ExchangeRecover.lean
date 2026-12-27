module

public import ThreeGlobal.ExchangeRecoverAlternatives
public import ThreeGlobal.ExchangeRecoverCriterion
public import ThreeGlobal.ExchangeRecoverSeparate

/-!
# Recovering a full tower from orbitals and one integer

For full subset towers, the raw pair-orbit relation forgets exactly
the replacements of (4,2) by the two levels (2,1),(3,1). Within one
such equivalence class, the actual permutation-image order separates
all possible lists. Equivalently the interval support indicators on
the partition lattice suffice, as proved in
`Full.same_iff_partitionData`.

These are results up to permutation isomorphism. An arbitrary given
bijection preserving pair orbitals need not conjugate the groups.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {xs ys : List (ℕ × ℕ)}

theorem Tower.expansion_order (a : Tower π xs) (b : Tower ρ (expandSix xs)) :
    imageOrder ρ = 2 ^ orderLoss xs * imageOrder π := by
  rw [a.order,b.order,expandSix_order]

theorem Tower.pairs_order_iff (a : Tower π xs) (b : Tower ρ ys) :
    (∃ f, PairData π ρ f) ∧ imageOrder π = imageOrder ρ ↔ xs = ys := by
  rw [a.order,b.order,a.pairData_iff b]
  exact ⟨fun h => order_separates a.parameters b.parameters h.1 h.2,
    fun eq => by subst ys; exact ⟨rfl,rfl⟩⟩

/-- One additional integer suffices even when many six-point
ambiguities are present. Count the actual images, since the
presenting groups can have arbitrary kernels. -/
theorem Full.same_iff_pairs_order (h : Full π) (k : Full ρ) :
    (∃ e, SameAction π ρ e) ↔ (∃ f, PairData π ρ f) ∧ imageOrder π = imageOrder ρ := by
  obtain ⟨_,a⟩ := h.tower
  obtain ⟨_,b⟩ := k.tower
  exact (a.classifies b).symm.trans (a.pairs_order_iff b).symm

end ThreePlane.Exchange.Wreath
