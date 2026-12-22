module

public import Schubert.StalkAugment

@[expose] public section

/-!
# A local slice presenting the actual stalk

The field and absolute projections of a product separate maps. A based
absolute slice therefore recovers the relative stalk by remembering the
structural map to the field. The chart is allowed to have relations.
-/

noncomputable section
namespace Schubert.Stalk
open Schubert.Jet AlgebraicGeometry CategoryTheory

universe u
variable {X Y : Scheme.{u}} {K σ : Type u} [Field K] {v : σ → K}
    {I : Ideal (MvPolynomial σ K)} (hI : I ≤ RingHom.ker (evalK v).toRingHom)

attribute [local instance] algebra

/-- Affine tests at the given point, with specialization from the
identity point of the presentation ring. -/
structure Chart (p : Spec ↧K ⟶ Y) where
  value {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) : TestPoint hI ρ → (Spec ↧R ⟶ Y)
  center {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (a : TestPoint hI ρ) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ value ρ hρ a = p
  inj {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) : Function.Injective (value ρ hρ)
  onto {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (w : Spec ↧R ⟶ Y)
    (hw : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ w = p) : ∃ a, value ρ hρ a = w
  specializes {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (a : TestPoint hI ρ) :
    Spec.map (CommRingCat.ofHom a.val) ≫ value (R:=Local hI) (aug hI) (aug_unit hI)
      (generic hI) = value ρ hρ a

variable {hI} {p : Spec ↧K ⟶ Y} (c : Chart hI p)

def Chart.univ := c.value (R:=Local hI) (aug hI) (aug_unit hI) (generic hI)

variable (x : Spec ↧K ⟶ X) (base : X ⟶ Spec ↧K) (abs : X ⟶ Y)
    (hx : x ≫ base = 𝟙 _) (hp : x ≫ abs = p)
    (ext : ∀ {Z : Scheme.{u}} (f g : Z ⟶ X), f ≫ abs = g ≫ abs → f ≫ base = g ≫ base → f = g)
    (u : Spec ↧(Local hI) ⟶ X) (hu : u ≫ abs = c.univ)
    (hb : u ≫ base = Spec.map (CommRingCat.ofHom (scalar hI)))

include hx hp ext hu hb in
theorem Chart.iso :
    ∃ e : Local hI ≃+* ring x, Spec.map (CommRingCat.ofHom e.toRingHom) ≫ u = spec x := by
  refine exists_iso x (aug hI).toRingHom u base hx ?_ ?_ ?_
  · apply ext
    · rw [Category.assoc,hu,hp]
      exact c.center (R:=Local hI) (aug hI) (aug_unit hI) (generic hI)
    · rw [Category.assoc,hb,← Spec.map_comp,hx,← Spec.map_id,Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext fun t => (aug hI).commutes t)
  · intro f red he
    have constants : f.comp (scalar hI) = scalar hI := by
      have e := congrArg (· ≫ base) he
      rw [Category.assoc,hb,← Spec.map_comp,Spec.map_inj] at e
      exact congrArg CommRingCat.Hom.hom e
    let a : TestPoint (R:=Local hI) hI (aug hI) := ⟨f,RingHom.congr_fun constants,
      fun i => (RingHom.congr_fun red _).trans (aug_var hI i)⟩
    have test : a = generic hI := by
      apply c.inj (R:=Local hI) (aug hI) (aug_unit hI)
      rw [← c.specializes (R:=Local hI) (aug hI) (aug_unit hI) a]
      change Spec.map (CommRingCat.ofHom f) ≫ c.univ = c.univ
      rw [← hu,← Category.assoc,he]
    exact congrArg Subtype.val test
  · intro R _ _ ρ hρ w hw wb
    obtain ⟨a,ha⟩ := c.onto ρ hρ (w ≫ abs) (by rw [← Category.assoc,hw,hp])
    refine ⟨a.val,specialize_aug hI ρ a,ext _ _ ?_ ?_⟩
    · rw [Category.assoc,hu,Chart.univ,c.specializes ρ hρ a,ha]
    · rw [Category.assoc,hb,wb,← Spec.map_comp,Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext a.property.1)

end Schubert.Stalk
