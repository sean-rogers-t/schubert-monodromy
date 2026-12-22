module

public import Schubert.DoubleAlgebra
public import Schubert.StalkOrder

@[expose] public section

/-! # Transfer of the double-point criterion to a stalk map -/

noncomputable section
namespace Schubert.Double
open AlgebraicGeometry CategoryTheory IsLocalRing DualNumber

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C] [IsLocalRing D]

theorem map_double (e : A ≃+* C) {J : Ideal A} (h : DoublePoint J) :
    DoublePoint (J.map e.toRingHom) := by
  obtain ⟨sub,t,ht,nt,sq,gen⟩ := h
  have emax := map_maximalIdeal_of_surjective (R:=A) (S:=C) e.toRingHom e.surjective
  refine ⟨(Ideal.map_mono sub).trans_eq emax,e t,?_,?_,?_,?_⟩
  · rw [← emax]
    exact Ideal.mem_map_of_mem _ ht
  · rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    rintro ⟨a,ha,he⟩
    exact nt (e.injective he ▸ ha)
  · rw [← map_pow]
    exact Ideal.mem_map_of_mem _ sq
  · have hg := Ideal.map_mono (f:=e.toRingHom) gen
    rw [emax,Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hg
    exact hg

theorem transfer {φ : B →+* A} {ψ : D →+* C} (e : A ≃+* C) (d : B ≃+* D)
    (eq : ψ.comp d.toRingHom = e.toRingHom.comp φ)
    (h : DoublePoint ((maximalIdeal B).map φ)) :
    DoublePoint ((maximalIdeal D).map ψ) := by
  have t := map_double e h
  rw [Ideal.map_map,← eq,← Ideal.map_map,map_maximalIdeal_of_surjective _ d.surjective] at t
  exact t

universe u
open Schubert.Stalk

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

abbrev fiberIdealAt (f : X ⟶ Y) (p : X) :=
  (maximalIdeal (Y.presheaf.stalk (f p))).map (f.stalkMap p).hom

theorem stalk_transfer (f : X ⟶ Y) (x : Spec ↧K ⟶ X)
    {φ : B →+* A} (e : A ≃+* ring x) (b : B ≃+* ring (x ≫ f))
    (eq : (f.stalkMap (atPoint x)).hom.comp b.toRingHom = e.toRingHom.comp φ)
    (h : DoublePoint ((maximalIdeal B).map φ)) :
    DoublePoint (fiberIdealAt f (atPoint x)) :=
  transfer (A:=A) (B:=B) (C:=ring x) (D:=ring (x ≫ f)) (φ:=φ)
    (ψ:=(f.stalkMap (atPoint x)).hom) e b eq h

/-- The local fiber algebra (at a rational point after base change). -/
abbrev fiberRingAt (f : X ⟶ Y) (p : X) :=
  (X.presheaf.stalk p).carrier ⧸ fiberIdealAt f p

/-- Field structure obtained by the actual structural map. -/
abbrev scalars (x : Spec ↧K ⟶ X) (base : X ⟶ Spec ↧K) : Algebra K (ring x) :=
  (Spec.preimage (spec x ≫ base)).hom.toAlgebra

theorem fiber_iso (f : X ⟶ Y) (x : Spec ↧K ⟶ X)
    (base : X ⟶ Spec ↧K) (hx : x ≫ base = 𝟙 _)
    (h : DoublePoint (fiberIdealAt f (atPoint x))) :
    letI := scalars x base
    Nonempty (K[ε] ≃ₐ[K] ring x ⧸ fiberIdealAt f (atPoint x)) := by
  let := scalars x base
  have eb : Spec.preimage (spec x ≫ base) ≫ Scheme.stalkClosedPointTo x = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,spec_point,hx,Spec.map_id]
  let σ : ring x →ₐ[K] K := { (Scheme.stalkClosedPointTo x).hom with
    commutes' := fun c => congrArg (fun t => t c) eb }
  let : IsLocalHom σ.toRingHom := Scheme.isLocalHom_stalkClosedPointTo x
  exact dual_equiv (A:=ring x) σ h

end Schubert.Double
