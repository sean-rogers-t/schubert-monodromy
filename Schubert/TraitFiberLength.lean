module

public import Schubert.TraitFree
public import Schubert.FiberStalkRelative

@[expose] public section

/-!
# From a rational fiber to the ramification length

The local ring of the actual scheme-theoretic fiber is the source
stalk modulo the extended target maximal ideal. On this quotient
the module length agrees with length over the source stalk. The
residue extension of a pair of rational points is trivial.
-/

noncomputable section
namespace Schubert.Trait
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stalk FiberStalk

universe u

theorem length_quotient_iso {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} (e : (A ⧸ I) ≃+* B) :
    Module.length A (A ⧸ I) = Module.length B B := by
  let : Algebra (A ⧸ I) B := e.toRingHom.toAlgebra
  let u := AlgEquiv.ofBijective (Algebra.ofId (A ⧸ I) B) e.bijective
  rw [Module.length_eq_of_surjective (R:=A ⧸ I) (S:=A) Ideal.Quotient.mk_surjective,
    u.toLinearEquiv.length_eq,Module.length_eq_of_surjective (R:=B) (S:=A ⧸ I) e.surjective]

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Y) (x : Spec ↧K ⟶ X) (base : Y ⟶ Spec ↧K)
    (hx : (x ≫ f) ≫ base = 𝟙 _)

include hx

theorem fiber_length :
    Module.length (Ring (atPoint x)) (Double.fiberRingAt f (atPoint x)) =
    Module.length (ring (liftPoint f x)) (ring (liftPoint f x)) := by
  obtain ⟨e,_⟩ := quotient_iso x f (IsPullback.of_hasPullback f (x ≫ f)) (liftPoint f x)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) base hx
  exact length_quotient_iso e

theorem rational_residue :
    Function.Bijective (f.residueFieldMap (atPoint x)).hom := by
  obtain ⟨s,hs⟩ := split_res (x ≫ f) base hx
  refine ⟨(f.residueFieldMap (atPoint x)).hom.injective,?_⟩
  intro z
  obtain ⟨u,rfl⟩ := residue_surjective (R:=ring x) z
  refine ⟨residue (ring (x ≫ f)) (s (res x u)),?_⟩
  change residue (ring x) (localMap x f (s (res x u))) = residue _ u
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← res_mem_iff,map_sub]
  exact sub_eq_zero.mpr ((RingHom.congr_fun (res_eq x f) (s (res x u))).trans
    (RingHom.congr_fun hs (res x u)))

end Schubert.Trait
