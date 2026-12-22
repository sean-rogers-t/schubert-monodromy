module

public import Schubert.ValuationPlane
public import Schubert.GlobalProjection

@[expose] public section

/-! # The valuative lifting theorem for marked incidence

Every input, solution plane and marked line extends uniquely over the
valuation ring. Containment of any two extended subspaces is reflected
by the generic fiber. Applying this to the two incidences of each line
preserves the entire marked configuration.
-/

noncomputable section
namespace Schubert.Global
open Descent

variable (R K α β : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Fintype α] [Fintype β]
  {ι : Type*} (c : ι → ℕ)

/-- A tuple of Grassmannian inputs extends uniquely. -/
theorem valuation_inputs :
    Function.Bijective (mapInputs (α:=α) (β:=β) (c:=c) (algebraMap R K)) := by
  constructor
  · intro B C he
    exact funext fun i => (valuation_bijective R K α β (c i)).injective (congrFun he i)
  · intro B
    choose C h using fun i => (valuation_bijective R K α β (c i)).surjective (B i)
    exact ⟨C,funext h⟩

/-- A full marked incidence configuration extends uniquely. -/
theorem valuation_total :
    Function.Bijective (mapTotal (α:=α) (β:=β) (c:=c) (algebraMap R K)) := by
  have line := valuation_bijective R K α β (Fintype.card α + Fintype.card β - 1)
  have plane := valuation_bijective R K α β (Fintype.card β)
  have base := valuation_inputs R K α β c
  constructor
  · intro p q he
    apply total_ext
    · exact base.injective (congrArg project he)
    · exact plane.injective (congrArg (fun v => v.2.1) he)
    · exact fun i => line.injective (congrArg (fun v => (v.2.2 i).val) he)
  · intro p
    obtain ⟨B,hB⟩ := base.surjective p.1
    obtain ⟨H,hH⟩ := plane.surjective p.2.1
    choose L hL using fun i => line.surjective (p.2.2 i).val
    have incid (i : ι) : (L i).toSubmodule ≤ H.toSubmodule ⊓ (B i).toSubmodule := by
      apply le_inf
      · apply (valuation_le_iff K _ _).mp
        rw [hL,hH]
        exact (p.2.2 i).property.trans inf_le_left
      · apply (valuation_le_iff K _ _).mp
        have hBi : mapPlane (algebraMap R K) (B i) = p.1 i := congrFun hB i
        rw [hL,hBi]
        exact (p.2.2 i).property.trans inf_le_right
    exact ⟨⟨B,H,fun i => ⟨L i,incid i⟩⟩,total_ext hB hH hL⟩

variable {R K α β c}

/-- Every valuative square for the global marked incidence projection
has exactly one diagonal lift. -/
theorem valuation_lift (B : Inputs R α β c) (p : Total K α β c)
    (comm : project p = mapInputs (algebraMap R K) B) :
    ∃! q : Total R α β c, mapTotal (algebraMap R K) q = p ∧ project q = B := by
  have bij := valuation_total R K α β c
  obtain ⟨q,hq⟩ := bij.surjective p
  refine ⟨q,⟨hq,?_⟩,fun w hw => bij.injective (hw.1.trans hq.symm)⟩
  apply (valuation_inputs R K α β c).injective
  rw [← project_map,hq,comm]

end Schubert.Global
