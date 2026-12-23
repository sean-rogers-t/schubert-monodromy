module

public import ThreeFlags.Cell
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A free gauge over every flag cell divisor

Embed the original field in the algebraic closure of a rational function
field with one variable per upper triangular entry. Keep every strict
lower coordinate fixed under this embedding. The relation ideal on those
entries is unchanged, and all the new entries are algebraically independent
over the field of the cell coordinates.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open MvPolynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- A field in which all upper triangular entries can be chosen freely. -/
abbrev GaugeField (L ι : Type*) [Field L] (n : ℕ) :=
  AlgebraicClosure (FractionRing (MvPolynomial ↥((strictIndices ι n)ᶜ) L))

/-- The upper entries are the images of the polynomial variables. -/
def gaugeVariables (L ι : Type*) [Field L] (n : ℕ) :
    ↥((strictIndices ι n)ᶜ) → GaugeField L ι n :=
  let R := MvPolynomial ↥((strictIndices ι n)ᶜ) L
  fun t => algebraMap (FractionRing R) (GaugeField L ι n)
    (algebraMap R (FractionRing R) (X t))

/-- Independence holds over the entire original field. -/
theorem gaugeVariables_independent (L ι : Type*) [Field L] (n : ℕ) :
    AlgebraicIndependent L (gaugeVariables L ι n) := by
  let R := MvPolynomial ↥((strictIndices ι n)ᶜ) L
  let f := IsScalarTower.toAlgHom L R (FractionRing R)
  let g := IsScalarTower.toAlgHom L (FractionRing R) (GaugeField L ι n)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hg : Function.Injective g := FaithfulSMul.algebraMap_injective _ _
  exact ((algebraicIndependent_X _ L).map (f := f) hf.injOn).map (f := g) hg.injOn

private lemma independent_adjoin_image {M I J : Type*} [Field M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    (x : I → L) {y : J → M} (hy : AlgebraicIndependent L y) :
    AlgebraicIndependent
      (IntermediateField.adjoin K (Set.range fun i => algebraMap L M (x i))) y := by
  let E := IntermediateField.adjoin K (Set.range fun i => algebraMap L M (x i))
  let f := IsScalarTower.toAlgHom K L M
  have h : E ≤ f.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨x i,rfl⟩
  let e := AlgEquiv.ofInjectiveField f
  let p : E →ₐ[K] L := e.symm.toAlgHom.comp (IntermediateField.inclusion h)
  let _ : Algebra E L := p.toAlgebra
  let _ : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun a =>
    congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion h a)).symm
  exact hy.restrictScalars (algebraMap E L).injective

/-- Complete the parameter array by extending the cell entries and using
independent functions for the remaining coordinates. -/
def extendCell (x : ↥(strictIndices ι n) → L) :
    ι × Fin n × Fin n → GaugeField L ι n :=
  fun t => if h : t.2.1 < t.2.2 then algebraMap L _ (x ⟨t,h⟩)
    else gaugeVariables L ι n ⟨t,h⟩

theorem extendCell_strict (x : ↥(strictIndices ι n) → L) (t : ↥(strictIndices ι n)) :
    extendCell x t.val = algebraMap L (GaugeField L ι n) (x t) :=
  dite_eq_left t.property

theorem extendCell_free (K : Type*) [Field K] [Algebra K L]
    (x : ↥(strictIndices ι n) → L) : freeGauge K (extendCell x) := by
  have hl := funext (extendCell_strict x)
  have hu : (fun t : ↥((strictIndices ι n)ᶜ) => extendCell x t.val) = gaugeVariables L ι n :=
    funext fun t => dite_eq_right t.property
  unfold freeGauge
  rw [hl,hu]
  exact independent_adjoin_image x (gaugeVariables_independent L ι n)

/-- All polynomial relations on the strict lower coordinates are preserved. -/
theorem extendCell_kernel (K : Type*) [Field K] [Algebra K L]
    (x : ↥(strictIndices ι n) → L) :
    (aeval (R := K) (fun t : ↥(strictIndices ι n) => extendCell x t.val)).ker =
      (aeval (R := K) x).ker := by
  let f := IsScalarTower.toAlgHom K L (GaugeField L ι n)
  have he : (fun t : ↥(strictIndices ι n) => extendCell x t.val) = fun t => f (x t) :=
    funext (extendCell_strict x)
  rw [he,← comp_aeval x f]
  exact RingHom.ker_comp_of_injective _ (f := f.toRingHom)
    (FaithfulSMul.algebraMap_injective _ _)

theorem extendCell_spec (x : ↥(strictIndices ι n) → L)
    (ht : (aeval (R := K) x).ker.height = 1) :
    (∀ t : ↥(strictIndices ι n), extendCell x t.val = algebraMap L (GaugeField L ι n) (x t)) ∧
    cellDivisor K (extendCell x) ∧ freeGauge K (extendCell x) := by
  refine ⟨extendCell_strict x,?_,extendCell_free K x⟩
  unfold cellDivisor
  rwa [extendCell_kernel]

/-- Existence of the gauge required by the flag chart theorem. -/
theorem exists_cell_extension (x : ↥(strictIndices ι n) → L)
    (ht : (aeval (R := K) x).ker.height = 1) :
    ∃ y : ι × Fin n × Fin n → GaugeField L ι n,
      (∀ t : ↥(strictIndices ι n), y t.val = algebraMap L (GaugeField L ι n) (x t)) ∧
      cellDivisor K y ∧ freeGauge K y :=
  ⟨extendCell x,extendCell_spec x ht⟩

end ThreePlane.Frame
