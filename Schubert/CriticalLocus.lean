module

public import Schubert.GraphFamily
public import Schubert.DenseFrame
public import Schubert.SurvivingPivot
public import Schubert.EquationAxes

@[expose] public section

/-! # Intrinsic critical points on the finite open -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

def point (T : Data K α β a) : Relative.Marked k α β a :=
  marked k (a := a) T (IsLocalRing.closedPoint K)

def Good (T : Data K α β a) : Prop :=
  projection k α β a (point k T) ∈ finiteOpen k α β a

def Singular (T : Data K α β a) : Prop :=
  ¬ Regular T.2.1.toSubmodule (underlying T.1)

/-- Critical points witnessed over arbitrary extension fields. -/
def locus (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    Set (Relative.Marked k α β a) :=
  {x | ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (T : Data E α β a),
    point k T = x ∧ Good k T ∧ Singular T}

theorem project_point (T : Data K α β a) : projection k α β a (point k T) =
    input k (a := a) T.1 (IsLocalRing.closedPoint K) :=
  congrArg (fun f : Spec ↧K ⟶ Base k α β a => f (IsLocalRing.closedPoint K))
    (marked_projection k (a := a) T)

theorem good_iff (T : Data K α β a) : Good k T ↔ FiniteGeometric T.1 := by
  rw [Good, project_point]
  change (input k (a := a) T.1 ≫ down k α β a) (IsLocalRing.closedPoint K) ∈
    (problem α β a).finiteLocus ↔ _
  rw [input_down]
  exact (problem α β a).finite_inputs_iff _

theorem good_turn (p : Equiv.Perm (α ⊕ β)) (T : Data K α β a) :
    Good k (turnTotal p T) ↔ Good k T := by
  rw [Good, Good, project_point, project_point]
  exact finite_turn_iff p k T.1

theorem point_turn (p : Equiv.Perm (α ⊕ β)) (T : Data K α β a) :
    turnMarked p k a (point k T) = point k (turnTotal p T) :=
  congrArg (fun f : Spec ↧K ⟶ Relative.Marked k α β a => f (IsLocalRing.closedPoint K))
    (turn_marked p k a T)

variable {k} {T : Data K α β a} {z : SFrame K α β a}

theorem Good.finite (h : Good k T) (hz : AtFrame T z) :
    FiniteGeometric (inputPoints (forget z) hz.full) := by
  rw [hz.inputs]
  exact (good_iff k _).mp h

theorem Good.lines [Infinite K] (h : Good k T)
    (dim : 0 < Fintype.card α + Fintype.card β) (hz : AtFrame T z) : Model.LinePoint z :=
  Model.linePoint_of_finite z dim hz.full (h.finite hz)

theorem Good.tails [Infinite K] (h : Good k T)
    (dim : 0 < Fintype.card α + Fintype.card β) (hz : AtFrame T z) (i : ι) :
    Function.Injective (z.2.2.2 i).mulVec := by
  have hls := ((finite_fiber_iff _ dim).mp ((h.finite hz).rational _)).2
  obtain ⟨L,hL⟩ := tail_of_lines z hz.full hls i
  have inj := hL.injective
  rw [tail,forget,add_sub_cancel_left] at inj
  exact inj

theorem Good.singular_iff [Infinite K] (h : Good k T)
    (dim : 0 < Fintype.card α + Fintype.card β) (hz : AtFrame T z) :
    Singular T ↔ ¬ Function.Surjective (differential z) := by
  have e : underlying T.1 = planes (forget z) := by rw [← hz.inputs]; rfl
  unfold Singular
  rw [e,hz.solution,← GrassField.surjective_iff,
    intrinsic_iff z (marks_of_frames z hz.full) (h.tails dim hz)]

theorem Good.jacobian_iff [Infinite K] [DecidableEq ι] [DecidableEq β]
    (h : Good k T) (dim : 0 < Fintype.card α + Fintype.card β)
    (hz : AtFrame T z) (e : (ι × β) ≃ Out α β ι a) :
    Singular T ↔ aeval (entries z) (jacobian k (Extra α β a) e) = 0 := by
  have df := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  rw [h.singular_iff dim hz,← LinearMap.injective_iff_surjective_of_finrank_eq_finrank df,
    ← jacobian_ne_iff (k:=k) e z, not_ne_iff]

end Schubert.Divisorial
