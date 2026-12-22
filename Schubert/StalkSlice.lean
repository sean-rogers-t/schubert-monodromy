module

public import Schubert.StalkChart

@[expose] public section

/-! # The marked incidence and input local charts satisfy the universal test -/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Witness Jet

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ} [DecidableEq (TgtIdx α β a)] {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (z : SFrame K α β a) (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (FrameMap.forget z))
  (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)
  (op : OpenTail z.1.1 (FrameMap.forget z))
  (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
  (hx : (D.source _ x).2.1 = H z.1.1)
  (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))

attribute [local instance] algebra

def target (norm : Normalized s (FrameMap.forget z))
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    Chart (targetI_le s z) (x ≫ D.proj) where
  value ρ hρ p := (targetChart z s D ρ norm hρ (readTarget s z ρ norm p)).val
  center ρ hρ p := (same_target_point z D x hy ρ _).mpr
    (targetChart z s D ρ norm hρ (readTarget s z ρ norm p)).property
  inj ρ hρ := fun _ _ h => (readTarget_bijective s z ρ norm hρ).injective
    ((targetChart z s D ρ norm hρ).injective (Subtype.ext h))
  onto ρ hρ w hw := by
    let t : Model.BasedTarget z ρ D := ⟨w,(same_target_point z D x hy ρ w).mp hw⟩
    obtain ⟨r,hr⟩ := (targetChart z s D ρ norm hρ).surjective t
    obtain ⟨p,rfl⟩ := (readTarget_bijective s z ρ norm hρ).surjective r
    exact ⟨p,congrArg Subtype.val hr⟩
  specializes ρ hρ p := by
    let hi := targetI_le s z
    let φ := specialize hi ρ p
    have red : ∀ r, ρ (φ r) = aug hi r := RingHom.congr_fun (specialize_aug hi ρ p)
    have h := target_chart_map (R:=Local hi) z s norm D (aug hi) (aug_unit hi) ρ hρ φ red
      (readTarget (R:=Local hi) s z (aug hi) norm (generic hi))
    apply h.trans
    apply congrArg (fun r => (targetChart z s D ρ norm hρ r).val)
    have eq := readTarget_map (R:=Local hi) s z (aug hi) ρ φ red norm (generic hi)
    rw [show mapTestPoint (R:=Local hi) (aug hi) ρ φ red (generic hi) = p from generic_specialize hi ρ p] at eq
    exact Subtype.ext eq.symm

def source (norm : Normalized s (FrameMap.forget z))
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)
    (op : OpenTail z.1.1 (FrameMap.forget z))
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    Chart (sourceI_le s z) x where
  value ρ hρ p := (sourceChart z s D ρ dim lines norm op hρ (readSource s z ρ norm p)).val
  center ρ hρ p := (same_marked_point z dim lines D x hx hy ρ _).mpr
    (sourceChart z s D ρ dim lines norm op hρ (readSource s z ρ norm p)).property
  inj ρ hρ := fun _ _ h => (readSource_bijective s z ρ norm hρ).injective
    ((sourceChart z s D ρ dim lines norm op hρ).injective (Subtype.ext h))
  onto ρ hρ w hw := by
    let t : Model.BasedSource z ρ D := ⟨w,(same_marked_point z dim lines D x hx hy ρ w).mp hw⟩
    obtain ⟨r,hr⟩ := (sourceChart z s D ρ dim lines norm op hρ).surjective t
    obtain ⟨p,rfl⟩ := (readSource_bijective s z ρ norm hρ).surjective r
    exact ⟨p,congrArg Subtype.val hr⟩
  specializes ρ hρ p := by
    let hi := sourceI_le s z
    let φ := specialize hi ρ p
    have red : ∀ r, ρ (φ r) = aug hi r := RingHom.congr_fun (specialize_aug hi ρ p)
    have h := source_chart_map (R:=Local hi) z dim lines s norm op D (aug hi) (aug_unit hi) ρ hρ φ red
      (readSource (R:=Local hi) s z (aug hi) norm (generic hi))
    apply h.trans
    apply congrArg (fun r => (sourceChart z s D ρ dim lines norm op hρ r).val)
    have eq := readSource_map (R:=Local hi) s z (aug hi) ρ φ red norm (generic hi)
    rw [show mapTestPoint (R:=Local hi) (aug hi) ρ φ red (generic hi) = p from generic_specialize hi ρ p] at eq
    exact Subtype.ext eq.symm

end Schubert.Stalk
