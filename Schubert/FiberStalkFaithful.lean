module

public import Schubert.WitnessEtaleAt
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

/-!
# An injective local test after extending a residue field

For an augmented local algebra A over k with residue in K, the
localization of A ⊗[k] K at this lifted point is faithfully flat
over A, whether or not A is reduced or of finite type.
-/

noncomputable section
namespace Schubert.FiberStalk
open IsLocalRing TensorProduct

universe u
variable {k K A : Type u} [Field k] [Field K] [CommRing A] [IsLocalRing A]

theorem injective_local_flat {T : Type u} [CommRing T] [IsLocalRing T]
    (i : A →+* T) [IsLocalHom i] (hi : i.Flat) :
    Function.Injective i := by
  let : Algebra A T := i.toAlgebra
  have : Module.Flat A T := RingHom.flat_algebraMap_iff.mp hi
  have : IsLocalHom (algebraMap A T) := inferInstanceAs (IsLocalHom i)
  have : Module.FaithfullyFlat A T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A T

theorem faithful_test [Algebra k A] [Algebra k K] (ρ : A →ₐ[k] K)
    [hρ : IsLocalHom ρ.toRingHom] :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T)
      (i : A →+* T) (j : K →+* T) (π : T →+* K),
      IsLocalHom π ∧ Function.Injective i ∧ π.comp i = ρ.toRingHom ∧
      π.comp j = RingHom.id K ∧ i.comp (algebraMap k A) = j.comp (algebraMap k K) := by
  let R := A ⊗[k] K
  let ψ : R →ₐ[k] K := Algebra.TensorProduct.lift ρ (AlgHom.id k K) (fun _ _ => Commute.all _ _)
  let p := RingHom.ker ψ.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  let T := Localization.AtPrime p
  obtain ⟨π,hπ,unit⟩ := Witness.residue_lift ψ.toRingHom
  let i := (algebraMap R T).comp (algebraMap A R)
  let j := (algebraMap R T).comp Algebra.TensorProduct.includeRight.toRingHom
  have left : π.comp i = ρ.toRingHom := by
    apply RingHom.ext
    intro a
    change π (algebraMap R T (a ⊗ₜ[k] (1:K))) = _
    rw [hπ]
    change ψ (a ⊗ₜ[k] (1:K)) = ρ a
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  have right : π.comp j = RingHom.id K := by
    apply RingHom.ext
    intro t
    change π (algebraMap R T ((1:A) ⊗ₜ[k] t)) = _
    rw [hπ]
    change ψ ((1:A) ⊗ₜ[k] t) = t
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  have : IsLocalHom i := by
    refine ⟨fun a ha => hρ.map_nonunit a ?_⟩
    rw [← left]
    exact ha.map π
  refine ⟨T,inferInstance,inferInstance,i,j,π,⟨fun t ht => unit t ht.ne_zero⟩,
    injective_local_flat i ?_,left,right,?_⟩
  · apply RingHom.Flat.comp
    · exact RingHom.flat_algebraMap_iff.mpr inferInstance
    · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T p.primeCompl)
  · apply RingHom.ext
    intro r
    change algebraMap R T (algebraMap k A r ⊗ₜ[k] (1:K)) =
      algebraMap R T ((1:A) ⊗ₜ[k] algebraMap k K r)
    rw [← Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply']

end Schubert.FiberStalk
