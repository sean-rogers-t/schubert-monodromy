module

public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

/-!
# Reading ramification and residue degree on an arbitrary local model

For an arbitrary realization A of the localization at q, identify the
length in the definition of the ramification index with the length on A.
A bijective map of local residue fields forces inertia degree one by the
tower divisibility formula, without identifying two choices of the residue
field of q.
-/

noncomputable section
namespace Schubert.Trait
open IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] {S : Type*} [CommRing S] [Algebra R S]
  (q : Ideal S) [q.IsPrime] [q.LiesOver (maximalIdeal R)]
  (A : Type*) [CommRing A] [Algebra S A] [IsLocalization.AtPrime A q]
  [Algebra R A] [IsScalarTower R S A]

theorem ramification_length :
    q.ramificationIdx R = (Module.length A (A ⧸ (maximalIdeal R).map (algebraMap R A))).toNat := by
  let L := Localization.AtPrime q
  let f : L ≃ₐ[R] A := (IsLocalization.algEquiv q.primeCompl L A).restrictScalars R
  let : Algebra L A := f.toRingHom.toAlgebra
  have : IsScalarTower R L A := IsScalarTower.of_algHom f.toAlgHom
  let e : (L ⧸ (maximalIdeal R).map (algebraMap R L)) ≃ₐ[L]
      (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
    Ideal.quotientEquivAlg _ _ (AlgEquiv.ofBijective (Algebra.ofId L A) f.bijective)
      (by rw [IsScalarTower.algebraMap_eq R L A,Ideal.map_map]; congr)
  rw [Ideal.ramificationIdx_eq (maximalIdeal R) q,e.toLinearEquiv.length_eq,
    Module.length_eq_of_surjective f.surjective]

theorem ramification_one [IsLocalRing A]
    (h : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A) :
    q.ramificationIdx R = 1 := by
  rw [ramification_length R q A,h,ENat.toNat_eq_iff_eq_natCast,Nat.cast_one,
    Module.length_eq_one_iff,isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def]
  infer_instance

theorem ramification_pow [IsDomain A] [IsDiscreteValuationRing A] (e : ℕ)
    (h : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A ^ e) :
    q.ramificationIdx R = e := by
  rw [ramification_length R q A,h,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast]

omit [q.LiesOver (maximalIdeal R)] in
theorem inertia_one [IsLocalRing A] [IsLocalHom (algebraMap R A)]
    (h : Function.Bijective (ResidueField.map (algebraMap R A))) :
    q.inertiaDeg R = 1 := by
  have : (maximalIdeal A).LiesOver q := IsLocalization.AtPrime.liesOver_maximalIdeal A q
  have dvd := Ideal.inertiaDeg_below_dvd (R:=R) q (maximalIdeal A)
  have : (maximalIdeal A).inertiaDeg R = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R) (maximalIdeal A)]
    let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr h
  rw [this] at dvd
  exact Nat.eq_one_of_dvd_one dvd

end Schubert.Trait
