module

public import Schubert.AnalyticPlaneContinuity
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-! # Retractions and the open set of normalized frames -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {J V W T : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [TopologicalSpace T] {n : ℕ}

namespace Plane

theorem span_surj (P : Module.Grassmannian ℂ V n) : ∃ F : Frames V n, span F = P := by
  have dim := GrassField.dimension P
  let e : D V n ≃ₗ[ℂ] P.toSubmodule := LinearEquiv.ofFinrankEq _ _ (by
    unfold D
    rw [finrank_pi,Fintype.card_fin,← dim,Nat.add_sub_cancel])
  let g := P.toSubmodule.subtype.comp e.toLinearMap
  refine ⟨⟨LinearMap.toContinuousLinearMap g, P.toSubmodule.subtype_injective.comp e.injective,
    by omega⟩,?_⟩
  apply Module.Grassmannian.ext
  change LinearMap.range g = _
  rw [show g = _ from rfl,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    e.surjective),Submodule.range_subtype]

def rep (P : Module.Grassmannian ℂ V n) : Frames V n := (span_surj P).choose

theorem range_rep (P : Module.Grassmannian ℂ V n) :
    LinearMap.range (rep P).val.toLinearMap = P.toSubmodule :=
  congrArg Module.Grassmannian.toSubmodule (span_surj P).choose_spec

def Good (R : V →L[ℂ] D V n) (P : Module.Grassmannian ℂ V n) : Prop :=
  Set.InjOn R (P.toSubmodule : Set V)

theorem good_unit (R : V →L[ℂ] D V n) (F : Frames V n) :
    Good R (span F) ↔ IsUnit (R.comp F.val) := by
  constructor
  · intro h
    have inj : Function.Injective (R.comp F.val) := fun x y e =>
      F.property.1 (h (show F.val x ∈ (span F).toSubmodule from ⟨x,rfl⟩) ⟨y,rfl⟩ e)
    have sur : Function.Surjective (R.comp F.val).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
    let e := (LinearEquiv.ofBijective (R.comp F.val).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
    exact ⟨e.toUnit,rfl⟩
  · rintro h _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    have inv (z : D V n) : Ring.inverse (R.comp F.val) (R (F.val z)) = z :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ h) z
    have xy := (inv x).symm.trans ((congrArg (fun z : D V n => Ring.inverse (R.comp F.val) z) he).trans (inv y))
    exact congrArg F.val xy

theorem good_open (R : V →L[ℂ] D V n) : IsOpen {P | Good R P} := by
  apply isOpen_coinduced.mpr
  change IsOpen {F : Frames V n | Good R (span F)}
  simp_rw [good_unit]
  have c : Continuous (fun F : Frames V n => R.comp F.val) :=
    continuous_const.clm_comp continuous_subtypeVal
  exact (Units.isOpen (R:=D V n →L[ℂ] D V n)).preimage c

theorem retraction (P : Module.Grassmannian ℂ V n) : ∃ R : V →L[ℂ] D V n, Good R P := by
  obtain ⟨F,rfl⟩ := span_surj P
  obtain ⟨L,hL⟩ := F.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr F.property.1)
  let R := LinearMap.toContinuousLinearMap L
  have eq : R.comp F.val = 1 := ContinuousLinearMap.coe_injective hL
  exact ⟨R,(good_unit R F).mpr (eq.symm ▸ isUnit_one)⟩

end Plane
end Schubert.Analytic
