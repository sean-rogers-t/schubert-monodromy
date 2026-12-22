module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

/-! # Lifting geometric points through integral extensions

An algebraically closed field need not be faithful over the base.
First pass to the prime kernel and a prime above it, then apply the
embedding lemma to the resulting extension of domains.
-/

noncomputable section
namespace Schubert.Inertia

variable {A Ω : Type*} (B : Type*) [CommRing A] [CommRing B] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] [Field Ω] [IsAlgClosed Ω]

theorem lift (f : A →+* Ω) :
    ∃ g : B →+* Ω, ∀ x, g (algebraMap A B x) = f x := by
  have : f.ker.IsPrime := RingHom.ker_isPrime f
  have kg := (RingHom.injective_iff_ker_eq_bot (algebraMap A B)).mp
    (FaithfulSMul.algebraMap_injective A B)
  obtain ⟨P,hP,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S:=B) f.ker (by rw [kg]; exact bot_le)
  let : P.LiesOver f.ker := ⟨h.symm⟩
  let := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ f.ker) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (B ⧸ P) →ₐ[A ⧸ f.ker] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk P),fun x => g.commutes (Ideal.Quotient.mk f.ker x)⟩

end Schubert.Inertia
