module

public import ThreeGlobal.ProfileSpecialize
public import ThreeBridge.Transitive

/-!
# One orbit for points reached by the same integral family

The common kernel cuts out a single finite integral quotient of the
ordered-pair algebra. Conjugacy of embeddings then gives an actual
field automorphism, acting on both coordinates at once.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Trait ThreePlane.Cover
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

section Normal

variable {R T S E : Type} [CommRing R] [IsDomain R] [CommRing T] [Algebra R T]
    [Module.Finite R T] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Field E] [Algebra R E]

theorem conjugate_kernel (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra F E]
    [IsScalarTower R F E] [_root_.Normal F E]
    (f g : T →ₐ[R] E) (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    ∃ σ : E ≃ₐ[F] E, ∀ t, σ (f t) = g t := by
  let x := Ideal.kerLiftAlg f
  have hx (t : T) (ht : t ∈ f.ker) : g t = 0 := by
    change t ∈ RingHom.ker f.toRingHom at ht
    rw [h] at ht
    exact ht
  let y := Ideal.Quotient.liftₐ f.ker g hx
  have hi : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective _ _)
  have faith : FaithfulSMul R (T ⧸ f.ker) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro u v huv
    apply hi
    exact (x.commutes u).symm.trans ((congrArg x huv).trans (x.commutes v))
  have dom : IsDomain (T ⧸ f.ker) := (Ideal.kerLiftAlg_injective f).isDomain x
  have fin : Module.Finite R (T ⧸ f.ker) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R f.ker).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨σ,hσ⟩ := @genericAction_transitive R (T ⧸ f.ker) F E _ _ _ dom _ fin faith _ _ _ _ _ _ _ _ x y
  exact ⟨σ, fun t => DFunLike.congr_fun hσ (Ideal.Quotient.mk f.ker t)⟩

theorem conjugate_pair (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra F E]
    [IsScalarTower R F E] [_root_.Normal F E]
    (π ρ u v : S →ₐ[R] E)
    (h : RingHom.ker (tensorPair π ρ).toRingHom = RingHom.ker (tensorPair u v).toRingHom) :
    ∃ σ, genericAction R S F E σ π = u ∧ genericAction R S F E σ ρ = v := by
  obtain ⟨σ,hσ⟩ := conjugate_kernel F (tensorPair π ρ) (tensorPair u v) h
  refine ⟨σ,AlgHom.ext fun t => ?_,AlgHom.ext fun t => ?_⟩
  · have e := hσ (t ⊗ₜ[R] 1)
    simp only [tensorPair_tmul,map_one,mul_one] at e
    exact e
  · have e := hσ (1 ⊗ₜ[R] t)
    simp only [tensorPair_tmul,map_one,one_mul] at e
    exact e

end Normal

end ThreePlane.Profile
