module

public import Schubert.DimensionIntegral
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-! # Dimension of an affine domain via Noether normalization -/

noncomputable section
namespace Schubert.Dimension
open AlgebraicGeometry CategoryTheory Order
universe u

theorem affine (k R : Type u) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    ringKrullDim R = ((Algebra.trdeg k R).toNat : WithBot ℕ∞) := by
  obtain ⟨n,g,inj,hg⟩ := exists_integral_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin n) k
  let : Algebra P R := g.toRingHom.toAlgebra
  have : IsScalarTower k P R := IsScalarTower.of_algHom g
  have : Algebra.IsIntegral P R := ⟨hg⟩
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  rw [integral (R:=P) (S:=R) inj, ← trdeg_add_eq k P,
    trdeg_eq_zero_iff.mpr (Algebra.IsIntegral.isAlgebraic (R:=P) (A:=R)), add_zero]
  unfold P
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), MvPolynomial.trdeg_of_isDomain]
  simp [Nat.card_eq_fintype_card]

theorem spec (R : CommRingCat.{u}) : krullDim (Spec R) = ringKrullDim R := by
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum R),krullDim_orderDual]
  rfl

end Schubert.Dimension
