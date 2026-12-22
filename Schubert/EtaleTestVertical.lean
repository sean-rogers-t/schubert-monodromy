module

public import Schubert.EtaleTestDual
public import Schubert.WitnessEtale

@[expose] public section

/-! # Étale neighborhoods exclude vertical dual-number tangents

The diagonal of an étale morphism is an open immersion. Two morphisms
with coinciding reductions along a surjective map of spaces therefore
agree whenever they agree after projection. This applies even when the
two morphisms are not global sections of the same slice.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DualNumber

universe u
variable {X Y W T : Scheme.{u}} {K : Type u} [Field K]

/-- Exclusion of vertical first-order tangents at the specified point. -/
def NoVertical (f : X ⟶ Y) (x : Spec ↧K ⟶ X) : Prop :=
  ∀ v w : Spec ↧(K[ε]) ⟶ X,
    Spec.map (CommRingCat.ofHom (dual K).toRingHom) ≫ v = x →
    Spec.map (CommRingCat.ofHom (dual K).toRingHom) ≫ w = x →
    v ≫ f = w ≫ f → v = w

theorem etale_unique (f : X ⟶ Y) [Etale f] (r : T ⟶ W) (surj : Function.Surjective r)
    (v w : W ⟶ X) (same : r ≫ v = r ≫ w) (eq : v ≫ f = w ≫ f) : v = w := by
  let p := pullback.lift v w eq
  let j := pullback.diagonal f
  have comm : r ≫ p = (r ≫ v) ≫ j := by
    apply pullback.hom_ext
    · simp [p,j]
    · simp [p,j,same]
  have sub : Set.range p ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨t,rfl⟩ := surj u
    exact ⟨(r ≫ v) t,congrArg (fun h => h t) comm.symm⟩
  have he := IsOpenImmersion.lift_fac j p sub
  have eq' : p ≫ pullback.fst f f = p ≫ pullback.snd f f := by
    rw [← he,Category.assoc,Category.assoc]
    simp only [j,pullback.diagonal_fst,pullback.diagonal_snd]
  simpa only [p,pullback.lift_fst,pullback.lift_snd] using eq'

theorem etale_noVertical (f : X ⟶ Y) (x : Spec ↧K ⟶ X) (U : X.Opens)
    (hx : Set.range x ⊆ U) (et : Etale (U.ι ≫ f)) : NoVertical f x := by
  intro v w hv hw h
  let r := Spec.map (CommRingCat.ofHom (dual K).toRingHom)
  have surj : Function.Surjective r :=
    onto_spectrum _ (fun t => ⟨algebraMap K K[ε] t,(dual K).commutes t⟩) dual_nil
  have sub (a : Spec ↧(K[ε]) ⟶ X) (ha : r ≫ a = x) : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := surj p
    exact hx ⟨q,congrArg (fun t => t q) ha.symm⟩
  have hh : IsOpenImmersion.lift U.ι v (sub v hv) = IsOpenImmersion.lift U.ι w (sub w hw) := by
    apply etale_unique (U.ι ≫ f) r surj
    · rw [← cancel_mono U.ι, Category.assoc,Category.assoc,IsOpenImmersion.lift_fac,
        IsOpenImmersion.lift_fac,hv,hw]
    · rw [IsOpenImmersion.lift_fac_assoc,IsOpenImmersion.lift_fac_assoc,h]
  exact (IsOpenImmersion.lift_fac U.ι v (sub v hv)).symm.trans
    ((congrArg (· ≫ U.ι) hh).trans (IsOpenImmersion.lift_fac U.ι w (sub w hw)))


/-- Drop the freely specified structural map to the ground field. -/
theorem vertical_product (f : X ⟶ Y) (Z : Scheme.{u}) (x : Spec ↧K ⟶ X)
    (t : Spec ↧K ⟶ pullback f (prod.snd : Z ⨯ Y ⟶ Y))
    (ht : t ≫ pullback.fst _ _ = x) (h : NoVertical (pullback.snd _ _) t) :
    NoVertical f x := by
  intro v w hv hw hf
  let g := (prod.snd : Z ⨯ Y ⟶ Y)
  let r := Spec.map (CommRingCat.ofHom (dual K).toRingHom)
  let q := Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))
  have rq : r ≫ q = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id,Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun c => (dual K).commutes c)
  let y := prod.lift (q ≫ t ≫ pullback.snd f g ≫ prod.fst) (v ≫ f)
  have ry : r ≫ y = t ≫ pullback.snd f g := by
    apply prod.hom_ext
    · rw [Category.assoc,show y ≫ prod.fst = _ from prod.lift_fst _ _, ← Category.assoc,rq,
        Category.id_comp,Category.assoc]
    · change (r ≫ y) ≫ g = (t ≫ pullback.snd f g) ≫ g
      rw [Category.assoc,show y ≫ g = _ from prod.lift_snd _ _,← Category.assoc,hv,
        ← ht,Category.assoc,pullback.condition,Category.assoc]
  have vy : v ≫ f = y ≫ g := (prod.lift_snd _ _).symm
  have wy : w ≫ f = y ≫ g := hf.symm.trans vy
  have eq : pullback.lift v y vy = pullback.lift w y wy := by
    apply h
    · apply pullback.hom_ext
      · rw [Category.assoc,pullback.lift_fst,hv,ht]
      · rw [Category.assoc,pullback.lift_snd,ry]
    · apply pullback.hom_ext
      · rw [Category.assoc,pullback.lift_fst,hw,ht]
      · rw [Category.assoc,pullback.lift_snd,ry]
    · rw [pullback.lift_snd,pullback.lift_snd]
  simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst f g) eq

end Schubert.Witness
