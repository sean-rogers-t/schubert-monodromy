module

public import Schubert.ReducedCoordinates

@[expose] public section

/-! # Independent affine parameters for a product of Grassmannians -/

noncomputable section
namespace Schubert.Parametric
open Module Global Descent IsLocalRing

abbrev BaseIdx (α β : Type*) [Fintype α] [Fintype β] {ι : Type*} (c : ι → ℕ) :=
  Σ i, (α ⊕ β) × Fin (Fintype.card α + Fintype.card β - c i)

variable {R S K α β ι : Type*} [CommRing R] [CommRing S] [Field K]
  [Fintype α] [Fintype β] {c : ι → ℕ}

def baseColumns (x : BaseIdx α β c → R) (i : ι)
    (j : Fin (Fintype.card α + Fintype.card β - c i)) : Space R α β :=
  (fun r => x ⟨i,.inl r,j⟩, fun s => x ⟨i,.inr s,j⟩)

def Frames (x : BaseIdx α β c → R) (B : Inputs R α β c) : Prop :=
  ∀ i, (B i).toSubmodule = Submodule.span R (Set.range (baseColumns x i))

theorem Frames.unique {x : BaseIdx α β c → R} {B C : Inputs R α β c}
    (h : Frames x B) (h' : Frames x C) : B = C :=
  funext fun i => Grassmannian.ext ((h i).trans (h' i).symm)

theorem Frames.map {x : BaseIdx α β c → R} {B : Inputs R α β c}
    (h : Frames x B) (φ : R →+* S) : Frames (φ ∘ x) (mapInputs φ B) :=
  fun i => map_span φ (B i) _ (h i)

theorem frame_rank (B : Inputs K α β c) (i : ι) :
    finrank K (B i).toSubmodule =
      Fintype.card (Fin (Fintype.card α + Fintype.card β - c i)) := by
  have h := GrassField.dimension (B i)
  rw [finrank_prod,finrank_pi,finrank_pi] at h
  rw [Fintype.card_fin]
  omega

theorem local_frames [IsLocalRing R] (B : Inputs R α β c) :
    ∃ x : BaseIdx α β c → R, Frames x B := by
  let ρ := residue R
  have ex (i : ι) : ∃ v : Fin (Fintype.card α + Fintype.card β - c i) → Space R α β,
      (B i).toSubmodule = Submodule.span R (Set.range v) := by
    have rank := frame_rank (mapInputs ρ B) i
    obtain ⟨w,hw⟩ := spanning_columns _ rank
    obtain ⟨v,_,hv⟩ := lift_spanning_columns ρ residue_surjective
      (fun r => (residue_ne_zero_iff_isUnit r).mp) (B i) w hw rank
    exact ⟨v,hv⟩
  choose v hv using ex
  exact ⟨fun t => Reindex.coord (v t.1 t.2.2) t.2.1,hv⟩

theorem lift_frames (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (x : BaseIdx α β c → R) (B : Inputs K α β c) (h : Frames (ρ ∘ x) B) :
    ∃ D : Inputs R α β c, Frames x D := by
  have ex (i : ι) : ∃ P : Plane R α β (c i),
      P.toSubmodule = Submodule.span R (Set.range (baseColumns x i)) := by
    have rank := frame_rank B i
    have hdim := GrassField.dimension (B i)
    rw [finrank_prod,finrank_pi,finrank_pi] at hdim
    rw [h] at rank
    exact columns_plane ρ hρ (baseColumns x i) rank (by rw [Fintype.card_fin]; omega)
  choose D hD using ex
  exact ⟨D,hD⟩

end Schubert.Parametric
