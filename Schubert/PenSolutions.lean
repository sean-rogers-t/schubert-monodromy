module

public import Schubert.PenAvoidDifferential
public import Schubert.PenSymmetric

@[expose] public section

/-! # Returning the local curve to unmarked solution planes

Once all intersection lines are unique, two marked lifts in a fixed
chart cannot give the same unmarked solution of a given input. The
argument works in every choice of rows and column pivots.
-/

noncomputable section
namespace Schubert.PenSolutions
open FrameMap Intrinsic FrameInputs Global Reindex Analytic Module Topology Filter

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

/-- A solution viewed as a point of the complex Grassmannian. -/
def point {Y : TargetSpace α β a} (H : Solutions (Fintype.card α) (planes Y)) :
    SolutionsGr ℂ α β :=
  GrassField.ofSubmodule H.val _ (by rw [H.property.1,finrank_prod,finrank_pi,finrank_pi])

theorem point_injective (Y : TargetSpace α β a) :
    Function.Injective (point (Y:=Y)) :=
  fun _ _ eq => Subtype.ext (congrArg (fun W : SolutionsGr ℂ α β => W.toSubmodule) eq)

def IsSolution (Y : TargetSpace α β a) (H : SolutionsGr ℂ α β) : Prop :=
  ∀ i, Meets H.toSubmodule (planes Y i)

def equiv (Y : TargetSpace α β a) :
    Solutions (Fintype.card α) (planes Y) ≃ {H // IsSolution Y H} where
  toFun H := ⟨point H,H.property.2⟩
  invFun H := ⟨H.val.toSubmodule,solution_dim _,H.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Lines (Y : TargetSpace α β a) : Prop :=
  ∀ H : Solutions (Fintype.card α) (planes Y),
    ∀ i, finrank ℂ (H.val ⊓ planes Y i : Submodule ℂ _) = 1

/-- Permuting ambient rows and changing the order of the input columns
preserves the assertion about the intersection lines. -/
theorem rearranged_lines (Y : TargetSpace α β a) (lines : Lines Y)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) :
    Lines (rearrange Y p q) := by
  let E := Reindex.rows ℂ p
  intro H i
  let W := H.val.comap E.toLinearMap
  have hw : W.map E.toLinearMap = H.val := Submodule.map_comap_eq_of_surjective E.surjective _
  have dim : finrank ℂ W = Fintype.card α := by
    rw [← E.finrank_map_eq W,hw,H.property.1]
  have meet (j : ι) : Meets W (planes Y j) := by
    apply (meets_map_iff E.toLinearMap (by simp) (by simp)).mp
    rw [hw]
    have m := H.property.2 j
    rw [congrFun (rearrange_planes Y p q) j] at m
    exact m
  rw [congrFun (rearrange_planes Y p q) i,← hw,← Submodule.map_inf _ E.injective, E.finrank_map_eq]
  exact lines ⟨W,dim,meet⟩ i

variable (p : Equiv.Perm (α ⊕ β))

def projectPlane (z : SFrame ℂ α β a) : SolutionsGr ℂ α β :=
  planeRange (by rw [finrank_prod,finrank_pi,finrank_pi]) (unpivot p z) (unpivot_inj _ _)

theorem continuous_projectPlane :
    Continuous (projectPlane (α:=α) (β:=β) (a:=a) p) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact continuousAt_grass (unpivot p) (unpivot_inj p) (fun _ => rfl) z
    (fun c => (continuous_unpivot p c).continuousAt)

theorem project_eq {Y : TargetSpace α β a}
    {H : Solutions (Fintype.card α) (planes Y)} {z : SFrame ℂ α β a}
    (hg : H.val.map (Reindex.rows ℂ p).toLinearMap = graph z) :
    projectPlane p z = point H := by
  apply Grassmannian.ext
  apply Submodule.map_injective_of_injective (f := (Reindex.rows ℂ p).toLinearMap)
    (Reindex.rows ℂ p).injective
  exact (unpivot_graph p z).trans hg.symm

theorem same_lift (q : Cols (fun i => Fintype.card β - a i)) {Y : TargetSpace α β a}
    (inj : ∀ i, Function.Injective (frame Y i)) (lines : Lines Y)
    {z w : SFrame ℂ α β a} (hz : forget z = rearrange Y p q) (hw : forget w = rearrange Y p q)
    (eq : projectPlane p z = projectPlane p w) : z = w := by
  have gg : graph z = graph w := by
    rw [← unpivot_graph p z,← unpivot_graph p w]
    exact congrArg (fun H : SolutionsGr ℂ α β =>
      H.toSubmodule.map (Reindex.rows ℂ p).toLinearMap) eq
  have h := framedSolution_injective (rearrange Y p q) (rearrange_inj p Y inj q)
    (rearranged_lines Y lines p q)
  exact congrArg Subtype.val (h (a₁:=⟨z,hz⟩) (a₂:=⟨w,hw⟩) (Subtype.ext gg))

theorem finite_lifts (q : Cols (fun i => Fintype.card β - a i)) {Y : TargetSpace α β a}
    (inj : ∀ i, Function.Injective (frame Y i)) (lines : Lines Y)
    (fin : Finite (Solutions (Fintype.card α) (planes Y))) :
    Finite {w : SFrame ℂ α β a // forget w = rearrange Y p q} := by
  let F : {w : SFrame ℂ α β a // forget w = rearrange Y p q} → {H // IsSolution Y H} :=
    fun w => ⟨projectPlane p w.val,
      unpivot_meets p q Y w.val w.property (marks_of_frames _ (by
        rw [w.property]; exact rearrange_inj p Y inj q))⟩
  have := Finite.of_equiv _ (equiv Y)
  exact Finite.of_injective F (fun u v h => Subtype.ext
    (same_lift p q inj lines u.property v.property (congrArg Subtype.val h)))

end Schubert.PenSolutions
