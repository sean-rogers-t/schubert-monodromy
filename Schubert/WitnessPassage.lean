module

public import Schubert.WitnessLocal

@[expose] public section

/-! # Restricting the local lifting criterion to opens and pullbacks -/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X Y X' Y' : Scheme.{u}} {K : Type u} [Field K]
    {f : X ⟶ Y} {x : Spec ↧K ⟶ X}

/-- Nilpotent thickenings do not lose points. -/
theorem onto_spectrum {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A)
    (onto : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ)) :
    Function.Surjective (Spec.map (CommRingCat.ofHom φ)) := by
  change Function.Surjective (PrimeSpectrum.comap φ)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ φ onto]
  obtain ⟨n,hn⟩ := nil
  rw [← PrimeSpectrum.zeroLocus_pow _ (Nat.succ_ne_zero n),pow_succ,hn,zero_mul,
    Ideal.zero_eq_bot,PrimeSpectrum.zeroLocus_bot]

theorem local_lifts_restrict (lifts : LocalLiftsAt f x)
    (j : X' ⟶ X) (i : Y' ⟶ Y) [IsOpenImmersion j] [Mono i] (g : X' ⟶ Y')
    (sq : g ≫ i = j ≫ f) (v : Spec ↧K ⟶ X') (hv : v ≫ j = x) :
    LocalLiftsAt g v := by
  intro R A _ _ _ _ κ hκ φ onto nil u hu y hy
  let r := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have center : Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ u ≫ j = x := by
    rw [← Category.assoc,hu,hv]
  have comm : r ≫ y ≫ i = (u ≫ j) ≫ f := by
    rw [← Category.assoc,show r ≫ y = _ from hy,Category.assoc,sq,Category.assoc]
  obtain ⟨w,⟨hw,hf⟩,uniq⟩ := lifts R A κ hκ φ onto nil (u ≫ j) center (y ≫ i) comm
  have sub : Set.range w ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := onto_spectrum φ.toRingHom onto nil p
    exact ⟨u q,congrArg (fun h => h q) hw.symm⟩
  refine ⟨IsOpenImmersion.lift j w sub,⟨?_,?_⟩,?_⟩
  · rw [← cancel_mono j,Category.assoc,IsOpenImmersion.lift_fac,hw]
  · rw [← cancel_mono i,Category.assoc,sq,IsOpenImmersion.lift_fac_assoc,hf]
  · rintro t ⟨ht,hg⟩
    rw [← cancel_mono j,IsOpenImmersion.lift_fac]
    exact uniq (t ≫ j) ⟨by rw [← Category.assoc,ht],by rw [Category.assoc,← sq,← Category.assoc,hg]⟩

theorem local_lifts_pullback (lifts : LocalLiftsAt f x) (g : Y' ⟶ Y)
    (t : Spec ↧K ⟶ pullback f g) (ht : t ≫ pullback.fst f g = x) :
    LocalLiftsAt (pullback.snd f g) t := by
  intro R A _ _ _ _ κ hκ φ onto nil u hu y hy
  have center : Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ u ≫ pullback.fst f g = x := by
    rw [← Category.assoc,hu,ht]
  have comm : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ y ≫ g =
      (u ≫ pullback.fst f g) ≫ f := by
    rw [← Category.assoc,hy,Category.assoc,← pullback.condition,Category.assoc]
  obtain ⟨w,⟨hw,hf⟩,uniq⟩ := lifts R A κ hκ φ onto nil (u ≫ pullback.fst f g) center (y ≫ g) comm
  refine ⟨pullback.lift w y hf, ⟨?_,pullback.lift_snd _ _ _⟩,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,hw]
    · rw [Category.assoc,pullback.lift_snd,hy]
  · rintro v ⟨hv,vg⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact uniq _ ⟨by rw [← Category.assoc,hv],
        by rw [Category.assoc,pullback.condition,← Category.assoc,vg]⟩
    · rw [pullback.lift_snd,vg]

end Schubert.Witness
