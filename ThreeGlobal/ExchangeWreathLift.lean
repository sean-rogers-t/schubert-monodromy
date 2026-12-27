module

public import ThreeGlobal.ExchangeWreathFibers

/-!
# Passing between two actions on the same families of letters

If the original fiber action distinguishes permutations of letters,
then coordinates of any group element in that action determine their
effect at the new level. In particular a full action on (j-1)-subsets
can be lifted to the j-subsets, including the middle level.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Ψ Λ Y Z : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : Q →* Perm I}
  {α : Perm Λ →* Perm Y} {β : Perm Λ →* Perm Z}
  {e : Ω ≃ I × Y} {d : Ψ ≃ I × Z} {B : Setoid I}

/-- A common base movement and common letter permutations describe each
element on both families. No independence is assumed here. -/
def Coupled (π : G →* Perm Ω) (ρ : G →* Perm Ψ) (q : Q →* Perm I)
    (α : Perm Λ →* Perm Y) (β : Perm Λ →* Perm Z) (e : Ω ≃ I × Y) (d : Ψ ≃ I × Z) : Prop :=
  ∀ g, ∃ δ σ, Sends π q α e g δ σ ∧ Sends ρ q β d g δ σ

theorem Coupled.transfer [Nonempty Y] (h : Coupled π ρ q α β e d)
    (faith : Function.Injective α) {g : G} {δ : Q} {σ : I → Perm Λ}
    (s : Sends π q α e g δ σ) : Sends ρ q β d g δ σ := by
  obtain ⟨δ',σ',s',t'⟩ := h g
  intro i
  obtain ⟨idx,eq⟩ := (s i).same (s' i)
  rw [idx,faith eq]
  exact t' i

theorem Exact.lift [Nonempty Y] (stage : Exact π q α e B)
    (h : Coupled π ρ q α β e d) (faith : Function.Injective α) :
    Exact ρ q β d B := by
  constructor
  · intro g
    obtain ⟨δ,σ,c,s⟩ := stage.forward g
    exact ⟨δ,σ,c,h.transfer faith s⟩
  intro δ σ hc
  obtain ⟨g,hg⟩ := stage.backward δ σ hc
  exact ⟨g,h.transfer faith hg⟩

/-- Most directly applicable when an edge-intersection or edge-sum family
has size parameter j-1 and the original family has size parameter j. -/
theorem Exact.lift_subsets [Fintype Λ] {j k : ℕ} {a : Ω ≃ I × Subsets Λ j}
    {b : Ψ ≃ I × Subsets Λ k} (stage : Exact π q (subsetAction Λ j) a B)
    (h : Coupled π ρ q (subsetAction Λ j) (subsetAction Λ k) a b)
    (hj : 1 ≤ j) (hn : j < Fintype.card Λ) : Exact ρ q (subsetAction Λ k) b B := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Λ))
    (show j ≤ Finset.univ.card by rw [Finset.card_univ]; exact hn.le)
  have : Nonempty (Subsets Λ j) := ⟨⟨s,hs⟩⟩
  exact stage.lift h (subsetAction_injective hj hn)

end ThreePlane.Exchange.Wreath
