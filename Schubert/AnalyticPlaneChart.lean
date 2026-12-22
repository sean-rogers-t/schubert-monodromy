module

public import Schubert.AnalyticPlane

@[expose] public section

/-!
# Euclidean graph charts for the frame quotient

A fixed splitting identifies the open set of subspaces transverse
to its kernel with the entire vector space of graphs. This checks
the topology used to define the action on the Grassmannians.
-/

noncomputable section
namespace Schubert.Analytic.Plane
open Module Topology Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (R : V →L[ℂ] D V n) {P : Module.Grassmannian ℂ V n} (h : Good R P)

abbrev Block := D V n →L[ℂ] LinearMap.ker R.toLinearMap

abbrev Patch := {Q : Module.Grassmannian ℂ V n // Good R Q}

def graphMap (P : Module.Grassmannian ℂ V n) (A : Block R) : D V n →L[ℂ] V :=
  pick R P + (LinearMap.ker R.toLinearMap).subtypeL.comp A

include h in
theorem graph_left (A : Block R) (v : D V n) : R (graphMap R P A v) = v := by
  change R (pick R P v + (A v).val) = v
  rw [map_add,pick_left R h,show R (A v).val = 0 from (A v).property,add_zero]

def graphFrame (A : Block R) : Frames V n :=
  ⟨graphMap R P A,Function.LeftInverse.injective (graph_left R h A),by
    have := GrassField.dimension P
    omega⟩

def graphPlane (A : Block R) : Patch R :=
  ⟨span (graphFrame R h A),by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    change R (graphMap R P A x) = R (graphMap R P A y) at he
    rw [graph_left R h,graph_left R h] at he
    rw [he]⟩

def graphCoord (Q : Patch R) : Block R :=
  (pick R Q.val - pick R P).codRestrict (LinearMap.ker R.toLinearMap) (by
    intro v
    change R (pick R Q.val v - pick R P v) = 0
    rw [map_sub,pick_left R Q.property,pick_left R h,sub_self])

include h in
theorem graph_pick (A : Block R) : pick R (graphPlane R h A).val = graphMap R P A := by
  apply ContinuousLinearMap.ext
  intro v
  exact (graphPlane R h A).property (pick_mem R _ v)
    (show graphMap R P A v ∈ (graphPlane R h A).val.toSubmodule from ⟨v,rfl⟩)
    ((pick_left R (graphPlane R h A).property v).trans (graph_left R h A v).symm)

include h in
theorem graph_continuous : Continuous (graphPlane R h) := by
  have c : Continuous (graphMap R P) :=
    continuous_const.add (continuous_const.clm_comp continuous_id)
  have cf : Continuous (graphFrame R h) := c.subtype_mk _
  exact (continuous_span.comp cf).subtype_mk _

include h in
theorem coord_continuous : Continuous (graphCoord R h) := by
  apply continuous_iff_continuousAt.mpr
  intro Q
  apply continuousAt_map
  intro v
  have c := (pick_cont R Q.property).comp (continuous_subtypeVal.continuousAt (x:=Q))
  exact ((c.clm_apply (continuousAt_const (y:=v))).sub
    (continuousAt_const (y:=pick R P v))).codRestrict _

def graphChart : Patch R ≃ₜ Block R where
  toFun := graphCoord R h
  invFun := graphPlane R h
  left_inv Q := by
    apply Subtype.ext
    apply Module.Grassmannian.ext
    have eq : graphMap R P (graphCoord R h Q) = pick R Q.val := by
      apply ContinuousLinearMap.ext
      intro v
      change pick R P v + (pick R Q.val v - pick R P v) = _
      rw [add_comm,sub_add_cancel]
    change LinearMap.range (graphMap R P (graphCoord R h Q)).toLinearMap = _
    rw [eq,pick_range]
  right_inv A := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change pick R (graphPlane R h A).val v - pick R P v = (A v).val
    rw [graph_pick R h]
    change (pick R P v + (A v).val) - pick R P v = _
    rw [add_sub_cancel_left]
  continuous_toFun := coord_continuous R h
  continuous_invFun := graph_continuous R h

include h in
theorem ker_rank : finrank ℂ (LinearMap.ker R.toLinearMap) = n := by
  have surj : Function.Surjective R.toLinearMap := fun v => ⟨pick R P v,pick_left R h v⟩
  have eq := LinearMap.finrank_range_add_finrank_ker R.toLinearMap
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at eq
  have e : finrank ℂ (D V n) = finrank ℂ V - n := by
    unfold D
    rw [finrank_pi,Fintype.card_fin]
  have := GrassField.dimension P
  omega

theorem euclidean (P : Module.Grassmannian ℂ V n) :
    ∃ R : V →L[ℂ] D V n, Good R P ∧ IsOpen {Q | Good R Q} ∧
      finrank ℂ (LinearMap.ker R.toLinearMap) = n ∧
      ∃ e : Patch R ≃ₜ Block R, ∀ Q : Patch R, ∀ v,
        (e Q v).val = pick R Q.val v - pick R P v := by
  obtain ⟨R,h⟩ := retraction P
  exact ⟨R,h,good_open R,ker_rank R h,graphChart R h,fun _ _ => rfl⟩

end Schubert.Analytic.Plane
