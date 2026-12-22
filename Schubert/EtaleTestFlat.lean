module

public import Schubert.WitnessNeighborhood
public import Schubert.PointEtaleDescent

@[expose] public section

/-! # Descent of the local lifting test along a field extension

Over an arbitrary extension field, first apply the augmented local
test to a rational point of a flat base change, and then descend the
étale condition at the specified prime.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u
variable {X Y X' Y' : Scheme.{u}} {K : Type u} [Field K]

theorem local_lifts_of_isPullback {f : X ⟶ Y} {g : Y' ⟶ Y}
    {j : X' ⟶ X} {d : X' ⟶ Y'} (H : IsPullback j d f g)
    {x : Spec ↧K ⟶ X} (lifts : LocalLiftsAt f x)
    (t : Spec ↧K ⟶ X') (ht : t ≫ j = x) :
    LocalLiftsAt d t := by
  intro R A _ _ _ _ κ hκ φ onto nil u hu y hy
  have center : Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ u ≫ j = x := by
    rw [← Category.assoc,hu,ht]
  have comm : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ y ≫ g =
      (u ≫ j) ≫ f := by
    rw [← Category.assoc,hy,Category.assoc,← H.toCommSq.w,Category.assoc]
  obtain ⟨w,⟨hw,hf⟩,uniq⟩ := lifts R A κ hκ φ onto nil (u ≫ j) center (y ≫ g) comm
  refine ⟨H.lift w y hf, ⟨?_,H.lift_snd _ _ _⟩,?_⟩
  · apply H.hom_ext
    · rw [Category.assoc,H.lift_fst,hw]
    · rw [Category.assoc,H.lift_snd,hy]
  · rintro v ⟨hv,vg⟩
    apply H.hom_ext
    · rw [H.lift_fst]
      exact uniq _ ⟨by rw [← Category.assoc,hv],
        by rw [Category.assoc,H.toCommSq.w,← Category.assoc,vg]⟩
    · rw [H.lift_snd,vg]

variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] [Module.Flat R T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem etaleAt_of_local_lifts_flat
    (ξ : A →+* K) [hξ : (RingHom.ker ξ).IsPrime]
    (b : K →+* T) (σ : T →+* K)
    (hσ : ∀ r, σ (algebraMap R T r) = ξ (algebraMap R A r))
    (hb : ∀ c, σ (b c) = c)
    (lifts : LocalLiftsAt (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom ξ))) :
    Algebra.IsEtaleAt R (RingHom.ker ξ) := by
  let B := T ⊗[R] A
  let : Algebra R K := (ξ.comp (algebraMap R A)).toAlgebra
  let S : T →ₐ[R] K := { σ with commutes' := hσ }
  let E : A →ₐ[R] K := { ξ with commutes' := fun _ => rfl }
  let Ψ : B →ₐ[R] K := Algebra.TensorProduct.lift S E (fun _ _ => Commute.all _ _)
  have lt (r : T) : Ψ (algebraMap T B r) = σ r := by
    change Ψ (r ⊗ₜ[R] (1 : A)) = σ r
    dsimp only [Ψ]
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  have rt (a : A) : Ψ (algebraMap A B a) = ξ a := by
    change Ψ ((1 : T) ⊗ₜ[R] a) = ξ a
    dsimp only [Ψ]
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R T A B)).flip
  have l := local_lifts_of_isPullback h lifts (Spec.map (CommRingCat.ofHom Ψ.toRingHom))
    (by rw [← Spec.map_comp,Spec.map_inj]; exact CommRingCat.hom_ext (RingHom.ext rt))
  have : (RingHom.ker Ψ.toRingHom).IsPrime := RingHom.ker_isPrime _
  apply etaleAt_of_flat_baseChange (RingHom.ker ξ) (RingHom.ker Ψ.toRingHom)
  · ext a
    change Ψ (algebraMap A B a) = 0 ↔ ξ a = 0
    rw [rt]
  · exact etaleAt_of_local_lifts Ψ.toRingHom b (fun c => (lt (b c)).trans (hb c)) l

end Schubert.Witness
