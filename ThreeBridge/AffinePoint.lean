module

public import ThreeBridge.TraitPoints
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# The affine height-one point and its two field maps

For a homomorphism to a field whose kernel has height one, the stalk
of a normal Noetherian affine domain is a DVR. The local point and the
given geometric generic point factor through this same stalk.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Trait

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
variable {R L : Type u} [CommRing R] [Field L]

/-- The point of the affine spectrum selected by the given field map. -/
def affine_prime (y : R →+* L) : Spec ↧R :=
  Spec.map (CommRingCat.ofHom y) (closedPoint L)

theorem affine_prime_ideal (y : R →+* L) :
    (affine_prime y).asIdeal = RingHom.ker y := by
  change (maximalIdeal L).comap y = RingHom.ker y
  rw [maximalIdeal_eq_bot]
  rfl

/-- The field map factors through the stalk by a local map. -/
theorem affine_special (y : R →+* L) :
    ∃ _ : Algebra (Ring (affine_prime y)) L,
      IsLocalHom (algebraMap (Ring (affine_prime y)) L) ∧
      point (affine_prime y) L = Spec.map (CommRingCat.ofHom y) := by
  let v := Spec.map (CommRingCat.ofHom y)
  exact ⟨(Scheme.stalkClosedPointTo v).hom.toAlgebra, Scheme.isLocalHom_stalkClosedPointTo' v,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk v⟩

variable [IsDomain R]

/-- A height-one localization of a Noetherian normal domain is a DVR. -/
theorem dvr_at_height_one [IsNoetherianRing R] [IsIntegrallyClosed R]
    (p : PrimeSpectrum R) (h : p.asIdeal.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) := by
  let A := Localization.AtPrime p.asIdeal
  have hd : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal A, h]
    rfl
  have hdim : _root_.Ring.KrullDimLE 1 A := by
    rw [_root_.Ring.krullDimLE_iff, hd, Nat.cast_one]
  have nf : ¬ IsField A := by
    intro hf
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hd)
  have hc : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A
    p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
  apply ((IsDiscreteValuationRing.TFAE A nf).out 1 4).mpr
  refine ⟨hc, maximalIdeal A, ⟨isField_iff_maximalIdeal_eq.not.mp nf, inferInstance⟩, ?_⟩
  intro I hI
  exact eq_maximalIdeal (_root_.Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim I hI.1 hI.2)

/-- Transfer the localization criterion to the actual scheme stalk. -/
theorem affine_dvr [IsNoetherianRing R] [IsIntegrallyClosed R] (b : Spec ↧R)
    (h : b.asIdeal.height = 1) : IsDiscreteValuationRing (Ring b) := by
  let p : PrimeSpectrum R := b
  have := dvr_at_height_one p h
  let e : Ring b ≃+* Localization.AtPrime p.asIdeal :=
    (Spec.stalkIso ↧R p).commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

variable (F E : Type u) [Field F] [Field E]
    [Algebra R F] [IsFractionRing R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]

/-- Any prescribed fraction field of the affine domain remains a fraction
field of the stalk. The extension field receives its compatible map from
the stalk and recovers the original affine point. -/
theorem affine_generic (b : Spec ↧R) :
    ∃ (_ : Algebra (Ring b) F) (_ : Algebra (Ring b) E),
      IsFractionRing (Ring b) F ∧ IsScalarTower (Ring b) F E ∧
        point b E = Spec.map (CommRingCat.ofHom (algebraMap R E)) := by
  let p : PrimeSpectrum R := b
  let : Algebra R (Ring b) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime (Ring b) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hu (s : p.asIdeal.primeCompl) : IsUnit (algebraMap R F s.val) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    exact s.property ((IsFractionRing.to_map_eq_zero_iff.mp he).symm ▸ p.asIdeal.zero_mem)
  let i : Ring b →+* F := IsLocalization.lift hu
  let : Algebra (Ring b) F := i.toAlgebra
  have hi : i.comp (algebraMap R (Ring b)) = algebraMap R F :=
    IsLocalization.lift_comp hu
  have : IsScalarTower R (Ring b) F := IsScalarTower.of_algebraMap_eq' hi.symm
  let j := (algebraMap F E).comp i
  let : Algebra (Ring b) E := j.toAlgebra
  refine ⟨inferInstance, inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.asIdeal.primeCompl (Ring b) F,
    IsScalarTower.of_algebraMap_eq' rfl, ?_⟩
  have hj : j.comp (algebraMap R (Ring b)) = algebraMap R E := by
    rw [IsScalarTower.algebraMap_eq R F E, ← hi, RingHom.comp_assoc]
  unfold point
  rw [Spec.fromSpecStalk_eq']
  change Spec.map (CommRingCat.ofHom j) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Ring b))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hj]

/-- One affine height-one field map provides all the local base data
needed for the family theorem. The special field can be any field. -/
theorem affine_point [IsNoetherianRing R] [IsIntegrallyClosed R]
    (y : R →+* L) (ht : (RingHom.ker y).height = 1) :
    ∃ (b : Spec ↧R) (_ : IsDomain (Ring b)) (_ : IsDiscreteValuationRing (Ring b))
      (_ : Algebra (Ring b) L) (_ : Algebra (Ring b) F) (_ : Algebra (Ring b) E),
      IsLocalHom (algebraMap (Ring b) L) ∧ IsFractionRing (Ring b) F ∧
      IsScalarTower (Ring b) F E ∧ point b L = Spec.map (CommRingCat.ofHom y) ∧
      point b E = Spec.map (CommRingCat.ofHom (algebraMap R E)) := by
  obtain ⟨aL, hloc, hs⟩ := affine_special y
  obtain ⟨aF, aE, hfrac, htow, hg⟩ := affine_generic F E (affine_prime y)
  have hd := affine_dvr (affine_prime y) (by rw [affine_prime_ideal, ht])
  exact ⟨affine_prime y, inferInstance, hd, aL, aF, aE, hloc, hfrac, htow, hs, hg⟩

end ThreePlane.Trait
