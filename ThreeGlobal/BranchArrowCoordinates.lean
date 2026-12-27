module

public import ThreeGlobal.BranchArrowField
public import ThreeCover.HeightEntries

/-!
# Divisorial inertia at a tuple of independent coordinates

Use the actual coordinate subfield inside the given overfield.
The polynomial chart is the affine space with one variable per
coordinate, with no nonvanishing constraints.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Place ThreePlane.Cover MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Branch

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

abbrev coordField (K : Type) [Field K] [Algebra K L] (x : I → L) :=
  IntermediateField.adjoin K (Set.range x)

def inertia (K : Type) [Field K] [Algebra K L] (x : I → L) : Set (L ≃ₐ[coordField K x] L) :=
  let : Algebra (MvPolynomial I K) L := (aeval (R := K) x).toRingHom.toAlgebra
  divisorialInertia (MvPolynomial I K) (coordField K x) L

theorem coordinate_fraction {x : I → L} (hi : AlgebraicIndependent K x) :
    let : Algebra (MvPolynomial I K) (coordField K x) :=
      (aeval (R := K) (fieldEntries K x)).toRingHom.toAlgebra
    IsFractionRing (MvPolynomial I K) (coordField K x) := by
  intro
  let F := coordField K x
  have hf : AlgebraicIndependent K (fieldEntries K x) := AlgebraicIndependent.of_comp F.val hi
  have : FaithfulSMul (MvPolynomial I K) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  apply IsFractionRing.of_field
  intro z
  obtain ⟨u, hu, v, hv, he⟩ := IntermediateField.mem_adjoin_iff_div.mp z.property
  rw [Algebra.adjoin_range_eq_range_aeval] at hu hv
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hu
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hv
  refine ⟨p, q, F.val.injective ?_⟩
  change F.val z = F.val (aeval (fieldEntries K x) p / aeval (fieldEntries K x) q)
  rw [map_div₀, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval]
  exact he

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype I]

theorem interpolate {x : I → L} (hi : AlgebraicIndependent K x)
    (s : Set L) (hs : s.Finite) (ha : ∀ z ∈ s, IsAlgebraic (Algebra.adjoin K (Set.range x)) z)
    (τ : L ≃ₐ[coordField K x] L) :
    ∃ σ ∈ Subgroup.closure (inertia K x), ∀ z ∈ s, σ z = τ z := by
  let F := coordField K x
  let R := MvPolynomial I K
  let : Algebra R F := (aeval (R := K) (fieldEntries K x)).toRingHom.toAlgebra
  let : Algebra R L := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsFractionRing R F := coordinate_fraction hi
  have : IsScalarTower K R F :=
    IsScalarTower.of_algebraMap_eq fun k => ((aeval (fieldEntries K x)).commutes k).symm
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun p =>
    DFunLike.congr_fun (comp_aeval (fieldEntries K x) F.val).symm p
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E := algebraicClosure F L
  have : IsScalarTower K R E := IsScalarTower.to₁₂₄ K R F E
  have hd : DenseInertia R F E := fixed_dense R F E fun z =>
    (fixed_by_divisorial_inertia K I F E z).mp
  apply interpolate_algebraic hd s hs _ τ
  intro z hz
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range x)) F L).mp (ha z hz)

end Branch

end ThreePlane.Exchange
