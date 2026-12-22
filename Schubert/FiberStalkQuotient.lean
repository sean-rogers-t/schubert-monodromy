module

public import Schubert.FiberStalkPoint

@[expose] public section

/-!
# The stalk on a rational fiber is the quotient by the extended maximal ideal

The comparison applies to an arbitrary pullback square over the given
rational base point. All rings are local rings before completion.
-/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk Double

universe u
variable {X Y P : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) (f : X ⟶ Y)
    {g : P ⟶ X} {π : P ⟶ Spec ↧K} (H : IsPullback g π f (x ≫ f))
    (q : Spec ↧K ⟶ P) (qx : q ≫ g = x) (qπ : q ≫ π = 𝟙 _)

theorem split_res (base : X ⟶ Spec ↧K) (hx : x ≫ base = 𝟙 _) :
    ∃ s : K →+* ring x, (res x).comp s = RingHom.id K := by
  let b := Spec.preimage (spec x ≫ base)
  have eb : b ≫ Scheme.stalkClosedPointTo x = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,show Spec.map b = _ from Spec.map_preimage _,← Category.assoc,
      spec_point,hx,Spec.map_id]
  exact ⟨b.hom,congrArg CommRingCat.Hom.hom eb⟩

theorem residual_scalar (b : K →+* ring (x ≫ f))
    (hb : (res (x ≫ f)).comp b = RingHom.id K) :
    ∃ s : K →+* Quotient x f,
      (toQuotient x f).comp (localMap x f) = s.comp (res (x ≫ f)) ∧
        (quotientRes x f).comp s = RingHom.id K := by
  let m := localMap x f
  refine ⟨(toQuotient x f).comp (m.comp b),?_,?_⟩
  · apply RingHom.ext
    intro a
    have ha : a - b (res (x ≫ f) a) ∈ maximalIdeal (ring (x ≫ f)) := by
      rw [← res_mem_iff,map_sub,show res (x ≫ f) (b _) = _ from RingHom.congr_fun hb _,RingHom.id_apply,
        sub_self]
    have mem := Ideal.mem_map_of_mem m ha
    rw [map_sub] at mem
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr mem
  · change (res x).comp ((localMap x f).comp b) = _
    rw [← RingHom.comp_assoc,res_eq,hb]

include qx H qπ in
theorem quotient_iso (base : Y ⟶ Spec ↧K) (hx : (x ≫ f) ≫ base = 𝟙 _) :
    ∃ e : Quotient x f ≃+* ring q,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (toQuotient x f)) ≫ spec x = spec q ≫ g := by
  obtain ⟨b,hb⟩ := split_res (x ≫ f) base hx
  obtain ⟨s,hs,hs'⟩ := residual_scalar x f b hb
  let j := toQuotient x f
  let U := Spec.map (CommRingCat.ofHom j)
  let V := Spec.map (CommRingCat.ofHom s)
  have sq : (U ≫ spec x) ≫ f = V ≫ x ≫ f := by
    rw [Category.assoc]
    exact (comp_iff x f _ _).mpr hs
  let u := H.lift (U ≫ spec x) V sq
  have ug : u ≫ g = U ≫ spec x := H.lift_fst _ _ _
  have ub : u ≫ π = V := H.lift_snd _ _ _
  have center : Spec.map (CommRingCat.ofHom (quotientRes x f)) ≫ u = q := by
    apply H.hom_ext
    · rw [Category.assoc,ug,qx]
      dsimp only [U]
      rw [← Spec.map_comp_assoc]
      exact spec_point x
    · rw [Category.assoc,ub,qπ]
      dsimp only [V]
      rw [← Spec.map_comp,← Spec.map_id,Spec.map_inj]
      exact CommRingCat.hom_ext hs'
  have uniq (r : Quotient x f →+* Quotient x f)
      (hr : Spec.map (CommRingCat.ofHom r) ≫ u = u) : r = RingHom.id _ := by
    have a := congrArg (· ≫ g) hr
    rw [Category.assoc,ug,← Category.assoc,cancel_mono] at a
    dsimp only [U] at a
    rw [← Spec.map_comp,Spec.map_inj] at a
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom a
  have lift (R : Type u) [CommRing R] [Algebra K R] (σ : R →ₐ[K] K)
      (hσ : ∀ r, σ r ≠ 0 → IsUnit r) (w : Spec ↧R ⟶ P)
      (hw : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ w = q)
      (wb : w ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
      ∃ r : Quotient x f →+* R, σ.toRingHom.comp r = quotientRes x f ∧
        Spec.map (CommRingCat.ofHom r) ≫ u = w := by
    have : Nontrivial R := σ.toRingHom.domain_nontrivial
    have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
      by_cases h : σ a = 0
      · exact Or.inr (hσ _ (by rw [map_sub,map_one,h,sub_zero]; exact one_ne_zero))
      · exact Or.inl (hσ _ h))
    have : IsLocalHom σ.toRingHom := ⟨fun a ha => hσ a ha.ne_zero⟩
    obtain ⟨r,hr,hr'⟩ := factor_stalk x σ.toRingHom (w ≫ g)
      (by rw [← Category.assoc,hw,qx])
    have zero : kerFiber x f ≤ RingHom.ker r := by
      apply kills_fiber x f r (algebraMap K R)
      rw [← comp_iff,← Category.assoc,hr,Category.assoc,H.toCommSq.w,← Category.assoc,wb]
    let φ := Ideal.Quotient.lift (kerFiber x f) r (fun _ h => zero h)
    have e : Spec.map (CommRingCat.ofHom φ) ≫ U = Spec.map (CommRingCat.ofHom r) := by
      rw [← Spec.map_comp,Spec.map_inj]
      exact CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk _ _ _)
    refine ⟨φ,Ideal.Quotient.ringHom_ext hr',?_⟩
    apply H.hom_ext
    · rw [Category.assoc,ug,← Category.assoc,e,hr]
    · rw [Category.assoc,ub,wb]
      dsimp only [V]
      rw [← Spec.map_comp,Spec.map_inj]
      have eq := (comp_iff x f r (algebraMap K R)).mp
        (show _ from by
          rw [← Category.assoc,hr,Category.assoc,H.toCommSq.w,← Category.assoc,wb])
      apply CommRingCat.hom_ext
      have he : φ.comp ((toQuotient x f).comp (localMap x f)) =
          (algebraMap K R).comp (res (x ≫ f)) := eq
      rw [hs,← RingHom.comp_assoc] at he
      have ep := congrArg (fun v => v.comp b) he
      rw [RingHom.comp_assoc b,RingHom.comp_assoc b,hb,
        RingHom.comp_id,RingHom.comp_id] at ep
      exact ep
  obtain ⟨e,he⟩ := exists_iso q (quotientRes x f) u π qπ center (fun r _ => uniq r) lift
  refine ⟨e,?_⟩
  rw [← he,Category.assoc,ug]

end Schubert.FiberStalk
