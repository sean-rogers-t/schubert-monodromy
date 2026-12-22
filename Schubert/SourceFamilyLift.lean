module

public import Schubert.SourceFamilyData

@[expose] public section

/-! # From a presentation in a field fiber to an actual family -/

noncomputable section
namespace Schubert.Parametric
open Descent Reindex Global Module

universe u
variable {α β ι R K : Type*} [Fintype α] [Fintype β] [CommRing R] [Field K]
  {a : ι → ℕ}

theorem input_dim (hk : 0 < Fintype.card α) (T : Total K α β (Model.inputRanks α β a))
    (i : ι) : finrank K (T.1 i).toSubmodule = 1 + (Fintype.card β - a i) := by
  have h : finrank K (T.1 i).toSubmodule + (Fintype.card α + Fintype.card β -
      (1 + (Fintype.card β - a i))) = finrank K ((α → K) × (β → K)) :=
    GrassField.dimension (T.1 i)
  rw [finrank_prod,finrank_pi,finrank_pi] at h
  omega

theorem lift_presentation (hk : 0 < Fintype.card α) (ρ : R →+* K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (x : Idx α β a → R)
    (T : Total K α β (Model.inputRanks α β a)) (ht : Presents (ρ ∘ x) T) :
    ∃ D : Total R α β (Model.inputRanks α β a), Presents x D := by
  obtain ⟨H,hH⟩ := columns_plane ρ hρ (solutionColumns x)
    (n := Fintype.card β) (by rw [← solutionColumns_map,← ht.sol,solution_dim]) (by omega)
  have lh (i : ι) : ∃ L : Line R α β,
      L.toSubmodule = Submodule.span R (Set.range (lineColumns x i)) := by
    apply columns_plane ρ hρ
    · rw [← lineColumns_map,← ht.line,line_dim (by omega), Fintype.card_unit]
    · rw [Fintype.card_unit]
  have ih (i : ι) : ∃ B : Plane R α β (Model.inputRanks α β a i),
      B.toSubmodule = Submodule.span R (Set.range (inputColumns x i)) := by
    apply columns_plane ρ hρ
    · rw [← inputColumns_map,← ht.inp,input_dim hk,Fintype.card_sum,Fintype.card_unit,
        Fintype.card_fin]
    · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  choose L hL using lh
  choose B hB using ih
  have le (i : ι) : (L i).toSubmodule ≤ H.toSubmodule ⊓ (B i).toSubmodule := by
    rw [hL,hH,hB]
    exact marked_incidence x i
  exact ⟨⟨B,H,fun i => ⟨L i,le i⟩⟩,hH,hL,hB⟩

/-- One actual family through the specified field point, with a single
description valid after every scalar extension. -/
theorem present_family (hk : 0 < Fintype.card α) (ρ : R →+* K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (x : Idx α β a → R)
    (T : Total K α β (Model.inputRanks α β a)) (ht : Presents (ρ ∘ x) T) :
    ∃ D : Total R α β (Model.inputRanks α β a), mapTotal ρ D = T ∧
      ∀ (E : Type u) [Field E] (φ : R →+* E), Presents (φ ∘ x) (mapTotal φ D) := by
  obtain ⟨D,hD⟩ := lift_presentation hk ρ hρ x T ht
  exact ⟨D,presents_unique (hD.map ρ) ht,fun _ _ φ => hD.map φ⟩

end Schubert.Parametric
