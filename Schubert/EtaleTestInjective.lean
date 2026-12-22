module

public import Schubert.EtaleTestVertical

@[expose] public section

/-! # Detecting the kernel of the framed differential on the actual scheme

Every vector in the kernel preserves the normalized target frame to
first order. Thus the chart equivalences give two scheme lifts over the
same input, so uniqueness forces the vector to vanish.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β]
    {a : ι → ℕ} (z : SFrame K α β a) (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : Model.LinePoint z) (op : OpenTail z.1.1 (FrameMap.forget z))

include dim lines op in
theorem inj_of_chart {γ : ι → Type u} [∀ i, Fintype (γ i)]
    (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
    (norm : Normalized s (FrameMap.forget z))
    (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
    (nv : NoVertical D.proj x) : Function.Injective (differential z) := by
  apply dual_injective s z norm
  intro u v h
  let hρ := detects_units (dual K) dual_nil
  let e := sourceChart z s D (dual K) dim lines norm op hρ
  have based (w : BasedSource s z (dual K)) :=
    (same_marked_point z dim lines D x hx hy (dual K) _).mpr (e w).property
  apply e.injective
  apply Subtype.ext
  apply nv _ _ (based u) (based v)
  dsimp only [e]
  rw [chart_square,chart_square,h]

include dim lines op in
theorem injective_of_noVertical (inj : ∀ i, Function.Injective (frameLin (FrameMap.forget z) i))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
    (nv : NoVertical D.proj x) : Function.Injective (differential z) := by
  let d := fun i => Fintype.card β - a i
  let γ := Complement K α β d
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
  exact inj_of_chart z dim lines op s norm

end Schubert.Witness
