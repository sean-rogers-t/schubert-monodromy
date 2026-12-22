module

public import Schubert.PenTransfer

@[expose] public section

/-! # Passing from loops in a subset to the restricted topological cover -/

noncomputable section
namespace Schubert.PenMotion
open Equiv

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (cov : IsCoveringMap p) (s : Set X)

/-- A point of the restricted fiber is exactly a point of the original
fiber with the extra proof of membership in the inverse image. -/
def fiberEquiv (p : E → X) (s : Set X) (b : s) :
    ((s.restrictPreimage p) ⁻¹' {b}) ≃ (p ⁻¹' {b.val}) where
  toFun u := ⟨u.val.val,congrArg Subtype.val (show s.restrictPreimage p u.val = b from u.property)⟩
  invFun u := ⟨⟨u.val,show p u.val ∈ s from (show p u.val = b.val from u.property).symm ▸
    b.property⟩,Subtype.ext u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrict_full (f : C(Y,X)) (mem : ∀ y, f y ∈ s) (y : Y) (h : Full cov f y) :
    Function.Surjective ((cov.restrictPreimage s).monodromyPerm ⟨f y,mem y⟩) := by
  let j : C(Y,s) := ⟨fun t => ⟨f t,mem t⟩, f.continuous.subtype_mk _⟩
  let g : C(s,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let e := fiberEquiv p s (j y)
  let c := cov.restrictPreimage s
  intro π
  obtain ⟨γ,hγ⟩ := h (e.symm.trans (π.trans e))
  refine ⟨.of (.mk (γ.map j.continuous)),Perm.ext fun t => e.injective ?_⟩
  have eq := motion_transfer c cov Subtype.val g continuous_subtypeVal (fun _ => rfl)
    (j y) e (fun _ => rfl) (γ.map j.continuous) t
  change act cov f γ (e t) = _ at eq
  rw [hγ] at eq
  exact eq.symm.trans (by simp)

end Schubert.PenMotion
