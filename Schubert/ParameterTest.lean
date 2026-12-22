module

public import Schubert.ParameterClear

@[expose] public section

/-! # Geometric detection of spread parameters

Test at a K-valued point of the base change using a K-algebra with
cube-zero kernel. Lifting the affine test to the base change uses the
actual pullback square, so its effect on geometric germs is preserved.
-/

noncomputable section
namespace Schubert.Parameter
open AlgebraicGeometry CategoryTheory Stalk FiberStalk

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X X' : Scheme.{u}} {base : X ⟶ Spec ↧k} {base' : X' ⟶ Spec ↧K} {r : X' ⟶ X}
    (pb : IsPullback r base' base (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (x : Spec ↧K ⟶ X') (hx : x ≫ base' = 𝟙 _)
    {A : Type u} [CommRing A] [Algebra k A] (i : Spec ↧A ⟶ X) [Mono i]
    (hi : i ≫ base = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (ψ : A →+* ring x) (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ i = spec x ≫ r)

include pb hx hi hψ in
theorem test_lift {R : Type u} [CommRing R] [IsLocalRing R] (ρ : R →+* K) [IsLocalHom ρ]
    (σ : K →+* R) (hs : ρ.comp σ = RingHom.id _) (D : A →+* R)
    (hD : ρ.comp D = (res x).comp ψ)
    (h0 : D.comp (algebraMap k A) = σ.comp (((res x).comp ψ).comp (algebraMap k A))) :
    ∃ v : ring x →+* R, ρ.comp v = res x ∧ v.comp ψ = D := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsψ : Spec.map (CommRingCat.ofHom ((res x).comp ψ)) ≫ i = x ≫ r := by
    change Spec.map (CommRingCat.ofHom ψ ≫ Scheme.stalkClosedPointTo x) ≫ i = _
    rw [Spec.map_comp_assoc,hψ,← Category.assoc,spec_point]
  have hh : Spec.map (CommRingCat.ofHom D) ≫ i ≫ base =
      Spec.map (CommRingCat.ofHom σ) ≫ j := by
    rw [hi,← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (D.comp (algebraMap k A))) = _
    rw [h0]
    change Spec.map (CommRingCat.ofHom (algebraMap k A) ≫
      CommRingCat.ofHom ((res x).comp ψ) ≫ CommRingCat.ofHom σ) = _
    rw [Spec.map_comp,Spec.map_comp,← hi,Category.assoc,← Category.assoc _ i,
      hsψ,Category.assoc,pb.toCommSq.w,← Category.assoc x,hx,Category.id_comp]
  let t := pb.lift (Spec.map (CommRingCat.ofHom D) ≫ i) (Spec.map (CommRingCat.ofHom σ))
    ((Category.assoc _ _ _).trans hh)
  have ht : Spec.map (CommRingCat.ofHom ρ) ≫ t = x := by
    apply pb.hom_ext
    · rw [Category.assoc,show t ≫ r = _ from pb.lift_fst _ _ _,← Spec.map_comp_assoc]
      change Spec.map (CommRingCat.ofHom (ρ.comp D)) ≫ i = _
      rw [hD,hsψ]
    · rw [Category.assoc,show t ≫ base' = _ from pb.lift_snd _ _ _,← Spec.map_comp,hx]
      change Spec.map (CommRingCat.ofHom (ρ.comp σ)) = _
      rw [hs]
      exact Spec.map_id _
  obtain ⟨v,hv,he⟩ := factor_stalk x ρ t ht
  refine ⟨v,he,?_⟩
  have rel : Spec.map (CommRingCat.ofHom ψ ≫ CommRingCat.ofHom v) =
      Spec.map (CommRingCat.ofHom D) := by
    rw [← cancel_mono i,Spec.map_comp_assoc,hψ,← Category.assoc,hv]
    exact pb.lift_fst _ _ _
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp rel)

include pb hx hi hψ in
theorem strong_of_derivative [CharZero K] (δ : Derivation k A A) (a : A)
    (ha : res x (ψ a) = 0) (hd : IsUnit (ψ (δ a))) : Strong (ψ a) := by
  let φ := (res x).comp ψ
  obtain ⟨v,hv,he⟩ := test_lift (R:=Test K) pb x hx i hi ψ hψ (reduce K) (const K) (reduce_const (K:=K))
    (eval₂ φ δ) (reduce_eval φ δ) (eval_constants φ δ)
  refine Strong.of_test x _ ha v (reduce K) test_cube hv ?_
  change v.comp ψ a ^ 2 ≠ 0
  rw [he]
  exact square_nonzero φ δ _ ha (hd.map (res x)).ne_zero

end Schubert.Parameter
