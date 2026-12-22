module

public import Schubert.Intrinsic
public import Schubert.PermuteGraphRows
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Flattening the two row blocks of a moving frame -/

noncomputable section
namespace Schubert.Staircase
open FrameMap Intrinsic Reindex

def flatten (k m : ℕ) : Ambient ℂ (Fin k) (Fin m) ≃ₗ[ℂ] (Fin (k+m) → ℂ) where
  toFun x r := coord x (finSumFinEquiv.symm r)
  invFun x := (fun i => x (finSumFinEquiv (.inl i)),fun i => x (finSumFinEquiv (.inr i)))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv x := by
    funext r
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective r
    simp only [Equiv.symm_apply_apply]
    cases r <;> rfl
  map_add' x y := funext fun _ => coord_add ℂ _ _ _
  map_smul' c x := funext fun _ => coord_smul ℂ _ _ _

theorem flatten_apply {k m : ℕ} (x : Ambient ℂ (Fin k) (Fin m)) (r : Fin (k+m)) :
    flatten k m x r = coord x (finSumFinEquiv.symm r) := rfl

def fixed {k m s : ℕ} {d : Fin s → ℕ} (y : Target ℂ (Fin k) (Fin m) d)
    (i : Fin s) : Submodule ℂ (Fin (k+m) → ℂ) :=
  (planes y i).map (flatten k m).toLinearMap

end Schubert.Staircase
