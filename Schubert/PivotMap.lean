module

public import Schubert.PivotBasis

@[expose] public section

/-! # Pivot coverage and change of coefficient ring -/

noncomputable section
namespace Schubert.Atlas
open Schubert.Descent Module

variable {R S T α β : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fintype α] [Fintype β] {n : ℕ}

def generators (p : Fin n → α ⊕ β) (P : Plane R α β n) : Set ((α → R) × (β → R)) :=
  (P.toSubmodule : Set _) ∪ Set.range (fun i => std R α β (p i))

theorem chart_iff_span (p : Fin n → α ⊕ β) (P : Plane R α β n) :
    IsChart p P ↔ Submodule.span R (generators p P) = ⊤ := by
  rw [IsChart, generators, Submodule.span_union, Submodule.span_eq,
    ← Submodule.map_mkQ_eq_top,Submodule.map_span,← Set.range_comp]
  rfl

theorem chart_iff_image (φ : R →+* S) (p : Fin n → α ⊕ β) (P : Plane R α β n) :
    IsChart p (mapPlane φ P) ↔
      Submodule.span S (mapAmbient φ '' generators p P) = ⊤ := by
  rw [chart_iff_span,generators,generators,Set.image_union,Submodule.span_union,
    Submodule.span_eq,Submodule.span_union,← Set.range_comp]
  have comp : mapAmbient φ ∘ (fun i => std R α β (p i)) = fun i => std S α β (p i) :=
    funext fun i => map_std φ (p i)
  rw [comp]
  rfl

theorem chart_map (φ : R →+* S) {p : Fin n → α ⊕ β} {P : Plane R α β n}
    (h : IsChart p P) : IsChart p (mapPlane φ P) := by
  rw [chart_iff_image]
  let N := Submodule.span S (mapAmbient φ '' generators p P)
  rw [chart_iff_span] at h
  apply top_unique
  rw [← (std S α β).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← map_std φ]
  have m : std R α β i ∈ Submodule.span R (generators p P) := by
    rw [h]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => mapAmbient φ x ∈ N) ?_ ?_ ?_ ?_ m
  · exact fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩
  · have hz : mapAmbient (α:=α) (β:=β) φ 0 = 0 :=
      Prod.ext (funext fun _ => map_zero φ) (funext fun _ => map_zero φ)
    rw [hz]
    exact N.zero_mem
  · intro x y _ _ hx hy
    have add : mapAmbient φ (x + y) = mapAmbient φ x + mapAmbient φ y :=
      Prod.ext (funext fun _ => map_add φ _ _) (funext fun _ => map_add φ _ _)
    rw [add]
    exact N.add_mem hx hy
  · intro a x _ hx
    have smul : mapAmbient φ (a • x) = φ a • mapAmbient φ x :=
      Prod.ext (funext fun _ => map_mul φ _ _) (funext fun _ => map_mul φ _ _)
    rw [smul]
    exact N.smul_mem _ hx

end Schubert.Atlas
