module

public import Schubert.InertiaResidue

@[expose] public section

/-! # Geometric special-fiber cardinality

For a finite algebra over a ring in residue characteristic zero,
each prime over the given prime contributes its inertia degree to the
geometric point count. Nilpotents are retained in the algebra. This
counts the underlying points, not the length of the fiber.
-/

noncomputable section
namespace Schubert.Inertia
open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (p : Ideal R) [p.IsPrime]
  (Ω : Type*) [Field Ω] [Algebra R Ω] [Algebra p.ResidueField Ω]
  [IsScalarTower R p.ResidueField Ω]

def kernelPrime (f : S →ₐ[R] Ω) : p.primesOver S := by
  refine ⟨f.toRingHom.ker,RingHom.ker_isPrime _,⟨?_⟩⟩
  ext r
  change r ∈ p ↔ f (algebraMap R S r) = 0
  rw [f.commutes,IsScalarTower.algebraMap_apply R p.ResidueField Ω,
    map_eq_zero_iff _ (algebraMap p.ResidueField Ω).injective,Ideal.algebraMap_residueField_eq_zero]

theorem special_card_at [IsAlgClosed Ω] [CharZero p.ResidueField]
    [Module.Finite R S] [Fintype (p.primesOver S)] :
    Nat.card (S →ₐ[R] Ω) = ∑ q : p.primesOver S, q.val.inertiaDeg R := by
  let k := kernelPrime (S:=S) p Ω
  have each (q : p.primesOver S) :
      Finite {f // k f = q} ∧ Nat.card {f // k f = q} = q.val.inertiaDeg R := by
    have : q.val.IsPrime := q.property.1
    have : q.val.LiesOver p := q.property.2
    let := Localization.AtPrime.algebraOfLiesOver p q.val
    let e : (q.val.ResidueField →ₐ[p.ResidueField] Ω) ≃ {f // k f = q} :=
      (residueEquiv p q.val Ω).trans (Equiv.subtypeEquivRight fun f =>
        show (k f).val = q.val ↔ k f = q from Subtype.ext_iff.symm)
    refine ⟨Finite.of_surjective _ e.surjective,?_⟩
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card,Ideal.inertiaDeg_eq p]
  have : ∀ q : p.primesOver S, Finite {f // k f = q} := fun q => (each q).1
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv k),Nat.card_sigma]
  exact Finset.sum_congr rfl fun q _ => (each q).2

theorem special_card (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R]
    [Algebra R S] [Module.Finite R S] [CharZero (maximalIdeal R).ResidueField]
    [Fintype ((maximalIdeal R).primesOver S)] :
    Nat.card (S →ₐ[R] AlgebraicClosure (maximalIdeal R).ResidueField) =
      ∑ q : (maximalIdeal R).primesOver S, q.val.inertiaDeg R :=
  special_card_at (maximalIdeal R) _

end Schubert.Inertia
