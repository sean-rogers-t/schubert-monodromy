module

public import Schubert.StalkRamification
public import Schubert.DoubleTransfer
public import Schubert.DoubleChart

@[expose] public section

/-!
# The actual local fiber at the lifted marked solution is a double point

Here K is the field of the surviving framed generic divisor. The
stalk quotient is computed on the actual scheme after scalar extension
to K. Its K-algebra structure comes from the structural morphism.
-/

noncomputable section
namespace Schubert.Double
open Stalk
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Witness Augmented

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}
    {k : Type*} [Field k] [Algebra k K] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem frame_chart_double [DecidableEq α] [DecidableEq (TgtIdx α β a)]
    {γ : ι → Type u} [∀ i, Fintype (γ i)]
    (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
    (norm : Normalized s (FrameMap.forget z)) (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
    (p : Spec ↧K ⟶ Limits.pullback D.proj
      (Limits.prod.snd : Limits.prod (Spec ↧K) D.Y ⟶ D.Y))
    (hp : p ≫ Limits.pullback.fst _ _ = x)
    (hb : p ≫ proj D.proj K ≫ Limits.prod.fst = 𝟙 _) :
    DoublePoint (fiberIdealAt (proj D.proj K) (atPoint p)) := by
  obtain ⟨u,b,eq⟩ := solution_stalks z s norm dim (lines_at z h.marks (Intrinsic.tail_inj h))
    (open_at z (Intrinsic.tail_inj h)) D x hx hy p hp hb
  have point := chart_double s h
  exact stalk_transfer (A:=sourceLocal s z) (B:=targetLocal s z) (proj D.proj K) p
    (φ:=pullback s z) u b eq point

theorem frame_double (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
    (p : Spec ↧K ⟶ Limits.pullback D.proj
      (Limits.prod.snd : Limits.prod (Spec ↧K) D.Y ⟶ D.Y))
    (hp : p ≫ Limits.pullback.fst _ _ = x)
    (hb : p ≫ proj D.proj K ≫ Limits.prod.fst = 𝟙 _) :
    DoublePoint (fiberIdealAt (proj D.proj K) (atPoint p)) := by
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
  revert D
  rw [← ranks]
  exact frame_chart_double s norm h dim

end Schubert.Double

namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Global Witness Augmented Stalk Double DualNumber

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}
    {k : Type*} [Field k] [Algebra k K] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- No presentation or comparison between the stalks is assumed. -/
theorem double_of_survives (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z)) :
    DoublePoint (fiberIdealAt (projection K α β a) (marked K (a:=a) t (IsLocalRing.closedPoint K))) := by
  let D := problem α β a
  let x := (D.source ↧K).symm t
  have eq : D.source _ x = t := Equiv.apply_symm_apply _ _
  refine frame_double h dim D x ?_ ?_ (marked K (a:=a) t) (marked_absolute K (a:=a) t) ?_
  · apply Module.Grassmannian.ext
    rw [eq,H_eq_graph,hx]
  · intro i
    rw [eq]
    exact congrFun hy i
  · exact (marked_field K (a:=a) t).trans (Spec.map_id _)


/-- The whole local algebra, including nilpotents, has exactly length two. -/
theorem dual_fiber_of_survives (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z)) :
    let x := marked K (a:=a) t
    letI := scalars x (toField K α β a)
    Nonempty (K[ε] ≃ₐ[K] ring x ⧸ fiberIdealAt (projection K α β a) (atPoint x)) := by
  exact fiber_iso (projection K α β a) (marked K (a:=a) t) (toField K α β a)
    ((marked_field K (a:=a) t).trans (Spec.map_id _)) (double_of_survives h dim t hx hy)

end Schubert.Relative
