module

public import Schubert.Represented
public import Schubert.ModelCompact
public import Schubert.ModelDiagonal
public import Schubert.ModelType
public import Schubert.TotalDescent
public import Schubert.ValuationIncidence
public import Schubert.GeometricOpen
public import Schubert.GeometricFiber
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

/-! # The maximal finite open in any scheme realization

The hypothesis Model supplies representations of the two functors.
The global morphism and its valuative criterion are derived. Under the
hypothesis that there are finitely many conditions we then identify
the largest finite open on all field-valued points, including points whose
residue fields are not algebraically closed.
-/

noncomputable section
namespace Schubert.Global.Model
open CategoryTheory AlgebraicGeometry ProperOpen

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ} (D : Model α β c)

set_option backward.isDefEq.respectTransparency false in
theorem valuative : ValuativeCriterion D.proj := by
  intro S
  let φ := CommRingCat.ofHom (algebraMap S.R S.K)
  have comm : project (D.source _ S.i₁) =
      mapInputs (algebraMap S.R S.K) (D.target _ S.i₂) := by
    rw [← D.proj_apply,S.commSq.w,D.target_nat]
    rfl
  obtain ⟨q,⟨hq,hb⟩,uniq⟩ := valuation_lift _ _ comm
  let l := (D.source (CommRingCat.of S.R)).symm q
  have hl : Spec.map φ ≫ l = S.i₁ := by
    apply (D.source _).injective
    rw [D.source_nat,show D.source _ l = q from Equiv.apply_symm_apply _ _]
    exact hq
  have hr : l ≫ D.proj = S.i₂ := by
    apply (D.target _).injective
    rw [D.proj_apply,show D.source _ l = q from Equiv.apply_symm_apply _ _]
    exact hb
  refine ⟨⟨⟨⟨l,hl,hr⟩⟩,fun p => ?_⟩⟩
  apply CommSq.LiftStruct.ext
  change p.l = l
  apply (D.source (CommRingCat.of S.R)).eq_symm_apply.mpr
  apply uniq
  constructor
  · exact (D.source_nat φ p.l).symm.trans (congrArg (D.source _) p.fac_left)
  · exact (D.proj_apply _ p.l).symm.trans (congrArg (D.target _) p.fac_right)

variable [Finite ι]

theorem finite_type : LocallyOfFiniteType D.proj :=
  D.locallyOfFiniteType_of_descend (fun R _ p => total_descend R p)

attribute [local instance] quasiCompact proj_quasiSeparated finite_type

theorem proper : IsProper D.proj := IsProper.of_valuativeCriterion _ D.valuative

def finiteLocus : D.Y.Opens :=
  let _ := D.proper
  finiteOpen D.proj

theorem maximal (U : D.Y.Opens) : IsFinite (D.proj ∣_ U) ↔ U ≤ D.finiteLocus :=
  let _ := D.proper
  restrict_isFinite_iff D.proj U

theorem finite_on_locus : IsFinite (D.proj ∣_ D.finiteLocus) :=
  (D.maximal _).mpr le_rfl

set_option backward.isDefEq.respectTransparency false in
theorem finite_iff {K : Type u} [Field K] (y : Spec ↧K ⟶ D.Y) :
    y (IsLocalRing.closedPoint K) ∈ D.finiteLocus ↔ FiniteGeometric (D.target _ y) := by
  let _ := D.proper
  let φ := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  have h := (D.liftsEquiv (Spec.map φ ≫ y)).finite_iff
  rw [D.target_nat] at h
  exact (mem_iff_finite_geometric D.proj y).trans h

theorem finite_inputs_iff {K : Type u} [Field K] (B : Inputs K α β c) :
    ((D.target ↧K).symm B) (IsLocalRing.closedPoint K) ∈ D.finiteLocus ↔
      FiniteGeometric B := by
  rw [D.finite_iff,Equiv.apply_symm_apply]

end Schubert.Global.Model
