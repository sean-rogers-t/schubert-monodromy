module

public import ThreeGlobal.DualInertiaAt

/-!
# Divisorial inertia under automorphisms of an affine base

The stalk map carries integral elements to integral elements, so a
single reduction over the old divisor gives a reduction over its
comap. This works over any domain with a specified fraction field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place

open ThreePlane.Trait AlgebraicGeometry CategoryTheory

section Pullback

variable {A B F E Ω : Type} [CommRing A] [CommRing B] [Field F] [Field E]
    [Algebra F E] [Algebra A E] [Algebra B E] [Field Ω] [Algebra A Ω]

/-- Compose a reduction with the induced map on integral elements.
The entire reduction, including the residue field, works for every
intertwined pair of automorphisms. -/
theorem pullback_reduction (t : B →+* A) [IsLocalHom t] (e : E →+* E)
    (h : (algebraMap A E).comp t = e.comp (algebraMap B E))
    [IsLocalHom (algebraMap A Ω)] (ρ : integralClosure A E →ₐ[A] Ω) :
    ∃ (_ : Algebra B Ω) (_ : IsLocalHom (algebraMap B Ω))
      (δ : integralClosure B E →ₐ[B] Ω), ∀ σ τ : E ≃ₐ[F] E,
      (∀ x, σ (e x) = e (τ x)) → Inertial ρ σ → Inertial δ τ := by
  let j : integralClosure B E →+* integralClosure A E :=
    (e.comp (integralClosure B E).val.toRingHom).codRestrict (integralClosure A E)
      (fun u => IsIntegral.map_of_comp_eq t e h u.property)
  let : Algebra B Ω := ((algebraMap A Ω).comp t).toAlgebra
  let δ : integralClosure B E →ₐ[B] Ω :=
    { ρ.toRingHom.comp j with
      commutes' := fun y => by
        change ρ (j (algebraMap B (integralClosure B E) y)) = algebraMap A Ω (t y)
        rw [← ρ.commutes]
        exact congrArg ρ (Subtype.ext (DFunLike.congr_fun h y).symm) }
  refine ⟨inferInstance, RingHom.isLocalHom_comp (algebraMap A Ω) t, δ, ?_⟩
  intro σ τ hστ hi u v hv
  apply hi (j u) (j v)
  change e (v : E) = σ (e (u : E))
  rw [hv, hστ]

end Pullback

section Centers

variable {R F E : Type} [CommRing R] [Field F] [Field E] [Algebra R E] [Algebra F E]

/-- Agreement over the affine base forces agreement on the stalk,
since the map from its spectrum to the base is a monomorphism. -/
theorem stalk_comp_algebraMap (γ : R →+* R) (e : E →+* E)
    (he : ∀ p : R, e (algebraMap R E p) = algebraMap R E (γ p)) (b : Spec ↧R)
    [Algebra (Ring b) E] [Algebra (Ring (Spec.map (CommRingCat.ofHom γ) b)) E]
    (hb : point b E = Spec.map (CommRingCat.ofHom (algebraMap R E)))
    (hc : point (Spec.map (CommRingCat.ofHom γ) b) E =
      Spec.map (CommRingCat.ofHom (algebraMap R E))) :
    (algebraMap (Ring b) E).comp ((Spec.map (CommRingCat.ofHom γ)).stalkMap b).hom =
      e.comp (algebraMap (Ring (Spec.map (CommRingCat.ofHom γ) b)) E) := by
  let f := Spec.map (CommRingCat.ofHom γ)
  have hs : Spec.map (CommRingCat.ofHom (algebraMap (Ring b) E)) ≫ Spec.map (f.stalkMap b) =
      Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap (Ring (f b)) E)) := by
    apply (cancel_mono ((Spec ↧R).fromSpecStalk (f b))).mp
    rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc,
      Category.assoc (Spec.map (CommRingCat.ofHom e))]
    change point b E ≫ f = _ ≫ point (Spec.map (CommRingCat.ofHom γ) b) E
    rw [hb, hc]
    unfold f
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      show e.comp (algebraMap R E) = (algebraMap R E).comp γ from RingHom.ext he]
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hs
  exact congrArg CommRingCat.Hom.hom hs

variable [IsDomain R] [Algebra R F] [IsFractionRing R F] [IsScalarTower R F E]

/-- Transport inertia to the comap of its specific height-one center. -/
theorem DivisorialAt.comap (γ : R ≃+* R) (e : E ≃+* E)
    (he : ∀ p : R, e (algebraMap R E p) = algebraMap R E (γ p))
    {b : Spec ↧R} {σ τ : E ≃ₐ[F] E} (hστ : ∀ x, σ (e x) = e (τ x))
    (hi : DivisorialAt R F E b σ) :
    DivisorialAt R F E (Spec.map (CommRingCat.ofHom γ.toRingHom) b) τ := by
  obtain ⟨ht, _, _, _, _, hb, Ω, _, _, _, _, _, ρ, hρ⟩ := hi
  let f := Spec.map (CommRingCat.ofHom γ.toRingHom)
  have ht' : (f b).asIdeal.height = 1 := (γ.height_comap b.asIdeal).trans ht
  obtain ⟨_, _, hf, hs, hc⟩ := affine_generic F E (f b)
  have h := stalk_comp_algebraMap γ.toRingHom e.toRingHom he b hb hc
  obtain ⟨_, hl, δ, hδ⟩ := pullback_reduction (F := F) (f.stalkMap b).hom e.toRingHom h ρ
  exact ⟨ht', _, _, hf, hs, hc, Ω, inferInstance, inferInstance, inferInstance,
    _, hl, δ, hδ σ τ hστ hρ⟩

omit [IsDomain R] [Algebra R F] [IsFractionRing R F] [IsScalarTower R F E] in
theorem comap_symm_comap_center (γ : R ≃+* R) (b : Spec ↧R) :
    Spec.map (CommRingCat.ofHom γ.symm.toRingHom)
      (Spec.map (CommRingCat.ofHom γ.toRingHom) b) = b := by
  apply PrimeSpectrum.ext
  ext x
  change γ (γ.symm x) ∈ b.asIdeal ↔ x ∈ b.asIdeal
  rw [γ.apply_symm_apply]

/-- The two inertia conditions agree when the extension automorphisms
are related by the same change of coordinates as their centers. -/
theorem divisorialAt_comap_iff (γ : R ≃+* R) (e : E ≃+* E)
    (he : ∀ p : R, e (algebraMap R E p) = algebraMap R E (γ p))
    (b : Spec ↧R) {σ τ : E ≃ₐ[F] E} (hστ : ∀ x, σ (e x) = e (τ x)) :
    DivisorialAt R F E b σ ↔ DivisorialAt R F E (Spec.map (CommRingCat.ofHom γ.toRingHom) b) τ := by
  refine ⟨DivisorialAt.comap γ e he hστ, fun hi => ?_⟩
  have he' (p : R) : e.symm (algebraMap R E p) = algebraMap R E (γ.symm p) := by
    apply e.injective
    rw [e.apply_symm_apply, he, γ.apply_symm_apply]
  have hτσ (x : E) : τ (e.symm x) = e.symm (σ x) := by
    apply e.injective
    rw [← hστ, e.apply_symm_apply, e.apply_symm_apply]
  have h := hi.comap γ.symm e.symm he' hτσ
  rwa [comap_symm_comap_center] at h

theorem divisorialInertia_conjugate_iff (γ : R ≃+* R) (e : E ≃+* E)
    (he : ∀ p : R, e (algebraMap R E p) = algebraMap R E (γ p))
    {σ τ : E ≃ₐ[F] E} (hστ : ∀ x, σ (e x) = e (τ x)) :
    σ ∈ divisorialInertia R F E ↔ τ ∈ divisorialInertia R F E := by
  rw [mem_divisorialInertia_iff, mem_divisorialInertia_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, hb.comap γ e he hστ⟩
  · rintro ⟨c, hc⟩
    refine ⟨_, (divisorialAt_comap_iff γ e he
      (Spec.map (CommRingCat.ofHom γ.symm.toRingHom) c) hστ).mpr ?_⟩
    have h := comap_symm_comap_center γ.symm c
    rw [RingEquiv.symm_symm] at h
    rwa [h]

end Centers

end ThreePlane.Place
