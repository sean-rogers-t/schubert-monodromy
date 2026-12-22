module

public import Schubert.WitnessNeighborhood

@[expose] public section

/-! # Characterizing the stalk by augmented local tests

An augmented local presentation with a universal centered map from
its spectrum is the actual stalk. It suffices to test against the stalk
itself and the presentation ring. The comparison lives before completion.
-/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {K : Type u} [Field K]
  (x : Spec ↧K ⟶ X)

abbrev atPoint := x (IsLocalRing.closedPoint K)
abbrev ring := (X.presheaf.stalk (atPoint x)).carrier

abbrev spec : Spec ↧(ring x) ⟶ X := X.fromSpecStalk _

theorem spec_point : Spec.map (Scheme.stalkClosedPointTo x) ≫ spec x = x :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk x

variable {A : Type u} [CommRing A] [IsLocalRing A]
    (ρ : A →+* K) [IsLocalHom ρ] (u : Spec ↧A ⟶ X)

theorem factor_stalk (center : Spec.map (CommRingCat.ofHom ρ) ≫ u = x) :
    ∃ g : ring x →+* A, Spec.map (CommRingCat.ofHom g) ≫ spec x = u ∧
      ρ.comp g = (Scheme.stalkClosedPointTo x).hom := by
  have eq : u (IsLocalRing.closedPoint A) = atPoint x := by
    have h : Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K) =
        IsLocalRing.closedPoint A := Spec_closedPoint
    rw [← h]
    exact congrArg (fun y => y (IsLocalRing.closedPoint K)) center
  have fac : ∃ g : ring x →+* A, Spec.map (CommRingCat.ofHom g) ≫ spec x = u := by
    unfold ring spec atPoint
    rw [show x (IsLocalRing.closedPoint K) = _ from eq.symm]
    exact ⟨(Scheme.stalkClosedPointTo u).hom,Scheme.Spec_stalkClosedPointTo_fromSpecStalk u⟩
  obtain ⟨g,hg⟩ := fac
  refine ⟨g,hg,?_⟩
  have e : Spec.map (CommRingCat.ofHom g ≫ CommRingCat.ofHom ρ) =
      Spec.map (Scheme.stalkClosedPointTo x) := by
    rw [← cancel_mono (spec x),Spec.map_comp_assoc,hg,center,spec_point]
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp e)

/-- Universal augmented tests identify the local presentation with the actual stalk. -/
theorem exists_iso (base : X ⟶ Spec ↧K) (hx : x ≫ base = 𝟙 _)
    (center : Spec.map (CommRingCat.ofHom ρ) ≫ u = x)
    (uniq : ∀ f : A →+* A, ρ.comp f = ρ → Spec.map (CommRingCat.ofHom f) ≫ u = u →
      f = RingHom.id A)
    (lift : ∀ (R : Type u) [CommRing R] [Algebra K R] (σ : R →ₐ[K] K),
      (∀ r, σ r ≠ 0 → IsUnit r) → ∀ w : Spec ↧R ⟶ X, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ w = x →
      w ≫ base = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      ∃ f : A →+* R, σ.toRingHom.comp f = ρ ∧ Spec.map (CommRingCat.ofHom f) ≫ u = w) :
    ∃ e : A ≃+* ring x, Spec.map (CommRingCat.ofHom e.toRingHom) ≫ u = spec x := by
  obtain ⟨g,hg,ge⟩ := factor_stalk x ρ u center
  let b := Spec.preimage (spec x ≫ base)
  let : Algebra K (ring x) := b.hom.toAlgebra
  have eb : b ≫ Scheme.stalkClosedPointTo x = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,show Spec.map b = _ from Spec.map_preimage _,← Category.assoc,
      spec_point,hx,Spec.map_id]
  let σ : ring x →ₐ[K] K := { (Scheme.stalkClosedPointTo x).hom with
    commutes' := fun c => congrArg (fun h => h c) eb }
  have hσ : ∀ r, σ r ≠ 0 → IsUnit r :=
    fun r hr => IsLocalHom.map_nonunit (f := (Scheme.stalkClosedPointTo x).hom) r
      (isUnit_iff_ne_zero.mpr hr)
  obtain ⟨f,fe,hf⟩ := lift (ring x) σ hσ (spec x) (spec_point x) (Spec.map_preimage _).symm
  have gf : g.comp f = RingHom.id A := by
    apply uniq
    · rw [← RingHom.comp_assoc,ge]
      exact fe
    · rw [CommRingCat.ofHom_comp,Spec.map_comp_assoc,hf,hg]
  have fg : f.comp g = RingHom.id (ring x) := by
    have h : Spec.map (CommRingCat.ofHom (f.comp g)) = 𝟙 _ := by
      rw [← cancel_mono (spec x),CommRingCat.ofHom_comp,Spec.map_comp_assoc,hg,hf,Category.id_comp]
    rw [← Spec.map_id,Spec.map_inj] at h
    exact congrArg CommRingCat.Hom.hom h
  let e : A ≃+* ring x :=
    { f with invFun := g
             left_inv := fun a => RingHom.congr_fun gf a
             right_inv := fun r => RingHom.congr_fun fg r }
  exact ⟨e,hf⟩

end Schubert.Stalk
