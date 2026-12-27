module

public import ThreeGlobal.ExchangeClosureOrbits

/-!
# Isometries of a full layer

Each copy of the subset action has its own exchange isometry. All
tuples occur once a label-preserving base permutation has been chosen.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {Q Ω I Λ : Type} [Group Q] {q : Q →* Perm I}
  {w : I → I → ℕ} {xs : List (ℕ × ℕ)} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

namespace Isometries

/-- Act on the fiber first, then move the base coordinate. -/
def assemble (e : Ω ≃ I × Subsets Λ j)
    (p : I → Isometries (@Johnson.dist Λ _ j)) (δ : Isometries w) :
    Isometries (stepNumber e w) := by
  let d := (prodCongrRight (fun i => (p i).val)).trans
    (prodCongr δ.val (Equiv.refl (Subsets Λ j)))
  let σ := e.symm.permCongr d
  have move (x : Ω) : e (σ x) = (δ.val (e x).1,(p (e x).1).val (e x).2) :=
    e.apply_symm_apply _
  refine ⟨σ,fun x y => ?_⟩
  by_cases h : (e x).1 = (e y).1
  · rw [stepNumber,stepNumber,ite_eq_left h,ite_eq_left (by rw [move,move,h])]
    rw [exchanges,exchanges,move,move,h]
    exact (p (e y).1).prop _ _
  rw [stepNumber,stepNumber,ite_eq_right h,ite_eq_right (by
    rw [move,move]; exact δ.val.injective.ne h),move,move]
  exact congrArg (j + ·) (δ.prop _ _)

theorem assemble_apply (e : Ω ≃ I × Subsets Λ j)
    (p : I → Isometries (@Johnson.dist Λ _ j)) (δ : Isometries w)
    (i : I) (x : Subsets Λ j) :
    e ((assemble e p δ).val (e.symm (i,x))) = (δ.val i,(p i).val x) := by
  change e (e.symm ((δ.val (e (e.symm (i,x))).1,
    (p (e (e.symm (i,x))).1).val (e (e.symm (i,x))).2))) = _
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem assemble_injective [Nonempty (Subsets Λ j)] (e : Ω ≃ I × Subsets Λ j) :
    Function.Injective (Function.uncurry (assemble e (w := w))) := by
  rintro ⟨p,δ⟩ ⟨q,γ⟩ (eq : assemble e p δ = assemble e q γ)
  have comp (i : I) (x : Subsets Λ j) : (δ.val i,(p i).val x) = (γ.val i,(q i).val x) := by
    rw [← assemble_apply e,← assemble_apply e,eq]
  obtain ⟨x⟩ := (inferInstance : Nonempty (Subsets Λ j))
  exact Prod.ext (funext fun i => Subtype.ext (Perm.ext fun y => (Prod.mk.inj (comp i y)).2))
    (Subtype.ext (Perm.ext fun i => (Prod.mk.inj (comp i x)).1))

theorem assemble_surjective [Fintype Λ] [Nonempty (Subsets Λ j)]
    (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) :
    Function.Surjective (Function.uncurry (assemble e (w := w))) := by
  rintro ⟨σ,h⟩
  obtain ⟨δ,hδ,hw⟩ := a.descend_perm h
  choose p hp using local_permutation e hδ
  have pres (i : I) : Johnson.Preserves (p i) := by
    intro x y
    have eq := h (e.symm (i,x)) (e.symm (i,y))
    rw [stepNumber_internal,stepNumber,ite_eq_left (by rw [hp,hp])] at eq
    rw [exchanges,hp,hp] at eq
    exact eq
  let l : I → Isometries (@Johnson.dist Λ _ j) := fun i => ⟨p i,pres i⟩
  let r : Isometries w := ⟨δ,hw⟩
  refine ⟨(l,r),Subtype.ext (Perm.ext fun x => e.injective ?_)⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  exact (assemble_apply e l r i y).trans (hp i y).symm

end Isometries

theorem Numbering.isometry_step [Fintype Λ] [Fintype I] [Nonempty (Subsets Λ j)]
    (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) :
    Nat.card (Isometries (stepNumber e w)) =
      Nat.card (Isometries (@Johnson.dist Λ _ j)) ^ Nat.card I * Nat.card (Isometries w) := by
  let b := Equiv.ofBijective _ ⟨Isometries.assemble_injective (w := w) e,
    Isometries.assemble_surjective a e⟩
  rw [← Nat.card_congr b,Nat.card_prod,Nat.card_fun]

end ThreePlane.Exchange.Wreath
