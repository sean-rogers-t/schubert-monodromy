module

public import Schubert.StalkIncidence

@[expose] public section

/-!
# The exact square on the actual marked projection after field extension

At the geometric lift of a surviving generic framed divisor point, the
pullback on the stalks of the K-schemes has an exact square as in the
local model. Here K is the field of the lift. We do not identify this
stalk with the stalk before extension of the ground field.
-/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Witness Augmented

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}
    {k : Type*} [Field k] [Algebra k K] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem frame_square (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
    (p : Spec ↧K ⟶ Limits.pullback D.proj
      (Limits.prod.snd : Limits.prod (Spec ↧K) D.Y ⟶ D.Y))
    (hp : p ≫ Limits.pullback.fst _ _ = x)
    (hb : p ≫ proj D.proj K ≫ Limits.prod.fst = 𝟙 _) :
    SquareAt (proj D.proj K) (atPoint p) := by
  classical
  let d := fun i => Fintype.card β - a i
  let γ := Complement K α β d
  have inj : ∀ i, Function.Injective (frameLin (FrameMap.forget z) i) :=
    Intrinsic.frame_inj z h.marks (Intrinsic.tail_inj h)
  let s : Splittings K α β d γ := fun i =>
    (GrassGraph.adapted _ (inj i)).trans
      ((LinearEquiv.refl K _).prodCongr (LinearEquiv.funCongrLeft K K Equiv.ulift))
  have norm : Normalized s (FrameMap.forget z) := by
    intro i
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,GrassGraph.proj_apply]
    simp only [s,LinearEquiv.trans_apply,GrassGraph.adapted_apply,LinearEquiv.prodCongr_apply]
    rfl
  have ranks : (fun i => Fintype.card (γ i)) = Model.inputRanks α β a :=
    (funext fun i => Fintype.card_ulift (Co K α β d i)).trans
      (GrassModels.co_ranks K α β a)
  have order := local_index s h norm
  revert D
  rw [← ranks]
  intro D x hx hy p hp hb
  exact square_of_chart z s norm dim (lines_at z h.marks (Intrinsic.tail_inj h))
    (open_at z (Intrinsic.tail_inj h)) D x hx hy p hp hb order

end Schubert.Stalk

namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Global Witness Augmented Stalk

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}
    {k : Type*} [Field k] [Algebra k K] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- No presentation or comparison between the stalks is assumed. -/
theorem square_of_survives (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z)) :
    SquareAt (projection K α β a) (marked K (a:=a) t (IsLocalRing.closedPoint K)) := by
  let D := problem α β a
  let x := (D.source ↧K).symm t
  have eq : D.source _ x = t := Equiv.apply_symm_apply _ _
  refine frame_square h dim D x ?_ ?_ (marked K (a:=a) t) (marked_absolute K (a:=a) t) ?_
  · apply Module.Grassmannian.ext
    rw [eq,H_eq_graph,hx]
  · intro i
    rw [eq]
    exact congrFun hy i
  · exact (marked_field K (a:=a) t).trans (Spec.map_id _)

end Schubert.Relative
