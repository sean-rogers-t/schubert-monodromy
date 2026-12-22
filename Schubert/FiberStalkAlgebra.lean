module

public import Schubert.FiberStalkQuotient

@[expose] public section

/-! # The stalk comparison respects the structural K-algebra -/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk Double

universe u
variable {X Y P : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) (f : X ⟶ Y)
    {g : P ⟶ X} {π : P ⟶ Spec ↧K} (H : IsPullback g π f (x ≫ f))
    (q : Spec ↧K ⟶ P) (qx : q ≫ g = x) (qπ : q ≫ π = 𝟙 _)


include qx H qπ in
theorem quotient_alg_iso (base : Y ⟶ Spec ↧K) (hx : (x ≫ f) ≫ base = 𝟙 _) :
    letI := scalars x (f ≫ base)
    letI := scalars q π
    Nonempty (Quotient x f ≃ₐ[K] ring q) := by
  let := scalars x (f ≫ base)
  let := scalars q π
  obtain ⟨e,he⟩ := quotient_iso x f H q qx qπ base hx
  let j := toQuotient x f
  let s := Spec.preimage (spec x ≫ f ≫ base)
  have eq : Spec.map (s ≫ CommRingCat.ofHom j ≫ CommRingCat.ofHom e.toRingHom) =
      spec q ≫ π := by
    rw [Spec.map_comp,Spec.map_comp,show Spec.map s = _ from Spec.map_preimage _,
      Category.assoc,← Category.assoc _ (spec x),← Category.assoc,he,Category.assoc]
    have gπ : g ≫ f ≫ base = π := by
      rw [← Category.assoc,H.toCommSq.w,Category.assoc,hx,Category.comp_id]
    rw [gπ]
  let h : e.toRingHom.comp ((toQuotient x f).comp s.hom) =
      (Spec.preimage (spec q ≫ π)).hom := by
    have h := congrArg Spec.preimage eq
    rw [Spec.preimage_map] at h
    exact congrArg CommRingCat.Hom.hom h
  exact ⟨AlgEquiv.ofCommutes e (RingHom.congr_fun h)⟩

end Schubert.FiberStalk
