module

public import Schubert.Derivative
public import Schubert.Extend
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Coordinate derivations on the algebraic extension of the affine chart

First extend the usual polynomial partials to the field of fractions
by the quotient rule. Then extend the derivations to the ambient field.
The coordinate-generated field contains the image of every fraction.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open MvPolynomial Schubert.Derivative

variable (K ι F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra (MvPolynomial ι K) F] [IsFractionRing (MvPolynomial ι K) F]
    [Algebra (MvPolynomial ι K) E] [IsScalarTower (MvPolynomial ι K) F E]
    [IsScalarTower K (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) E]

omit [Algebra K F] [IsScalarTower K F E] [IsScalarTower K (MvPolynomial ι K) F] in
/-- Fractions in the coordinates generate a field over which the
ambient extension is algebraic. -/
theorem algebraic_over_coordinates [Algebra.IsAlgebraic F E] :
    Algebra.IsAlgebraic
      (IntermediateField.adjoin K (Set.range fun i : ι => algebraMap (MvPolynomial ι K) E (X i)))
      E := by
  let A := MvPolynomial ι K
  let x := fun i : ι => algebraMap A E (X i)
  let L := IntermediateField.adjoin K (Set.range x)
  have eq : aeval (R := K) x = IsScalarTower.toAlgHom K A E :=
    MvPolynomial.algHom_ext fun i => aeval_X x i
  have mem (c : F) : algebraMap F E c ∈ L := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A c
    apply (IntermediateField.mem_adjoin_range_iff K x _).mpr
    refine ⟨a, b, ?_⟩
    rw [eq, map_div₀, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply,
      IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A F E]
  let f : F →+* L := (algebraMap F E).codRestrict L mem
  exact Algebra.IsAlgebraic.ringHom_of_comp_eq f (RingHom.id E) f.injective
    Function.surjective_id rfl

include F in
omit [IsScalarTower K (MvPolynomial ι K) E] in
/-- The extending derivations agree with the formal partial derivatives
on every polynomial, including constant polynomials. -/
theorem polynomial_partials [CharZero K] :
    ∃ D : ι → Derivation K E E, ∀ i (a : MvPolynomial ι K),
      D i (algebraMap (MvPolynomial ι K) E a) =
        algebraMap (MvPolynomial ι K) E (pderiv i a) := by
  let A := MvPolynomial ι K
  let u := IsScalarTower.toAlgHom K A F
  have inj : Function.Injective u := IsFractionRing.injective A F
  have frac (z : F) : ∃ a b : A, u b ≠ 0 ∧ z * u b = u a := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
    have ne : u b ≠ 0 := (map_ne_zero_iff u inj).mpr (nonZeroDivisors.ne_zero hb)
    exact ⟨a, b, ne, div_mul_cancel₀ _ ne⟩
  have : CharZero F := Algebra.charZero_of_charZero K F
  suffices ∀ i : ι, ∃ d : Derivation K E E, ∀ a : A,
      d (algebraMap A E a) = algebraMap A E (pderiv i a) from Classical.axiomOfChoice this
  intro i
  let g : A →ₗ[K] F := u.toLinearMap.comp (pderiv i).toLinearMap
  have mul (a b : A) : g (a * b) = u a * g b + u b * g a := by
    change u (pderiv i (a * b)) = u a * u (pderiv i b) + u b * u (pderiv i a)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  have base (r : K) : g (algebraMap K A r) = 0 := by
    change u (pderiv i (algebraMap K A r)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  have ker (a : A) (ha : u a = 0) : g a = 0 := by
    rw [(map_eq_zero_iff u inj).mp ha, map_zero]
  obtain ⟨d, hd⟩ := extend_to_field u g mul base ker frac
  obtain ⟨D, hD⟩ := extend (E := E) d
  refine ⟨D, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A F E, hD]
  exact congrArg (algebraMap F E) (hd a)

end ThreePlane.Place
