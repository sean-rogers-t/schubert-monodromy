module

public import ThreeGlobal.ExchangeGridSubset

/-!
# The local test determines membership in the permutation image
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

/-- Descent applies to the whole quotient action. The induction does
not choose unrelated local permutations until after parent motion has
been identified. Fullness realizes the entire tuple simultaneously. -/
theorem Numbering.lift_of_anchors (a : Numbering π xs z) (σ : Perm Ω)
    (hz : ∀ x y, z (σ x) (σ y) = z x y)
    (h : Anchors π z σ) : ∃ g, π g = σ := by
  induction a with
  | point one =>
    obtain ⟨x,hx⟩ := one
    exact ⟨1,Perm.ext fun v => (hx _).trans (hx _).symm⟩
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys w prev lo hi s ih =>
    have := subset_nontrivial lo hi
    obtain ⟨δ,hδ,hw⟩ := prev.descend_perm hz
    obtain ⟨r,rfl⟩ := ih δ hw (h.descend prev s hδ)
    have local_at (i : I) : ∃ ξ : Perm Λ, ∀ x, e (σ (e.symm (i,x))) =
        (q r i,subsetAction Λ j ξ x) := by
      obtain ⟨F,hF⟩ := local_permutation e hδ i
      obtain ⟨ξ,rfl⟩ := h.local_letter prev s lo hi hz i F hF
      exact ⟨ξ,hF⟩
    choose p hp using local_at
    obtain ⟨g,hg⟩ := s.backward r p (constant_bot p)
    refine ⟨g,Perm.ext fun x => ?_⟩
    obtain ⟨⟨i,u⟩,rfl⟩ := e.symm.surjective x
    exact e.injective ((hg i u).trans (hp i u).symm)

end ThreePlane.Exchange.Wreath
