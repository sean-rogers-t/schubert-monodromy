module

public import Schubert.StaircaseFrames
public import Schubert.StaircaseScaling
public import Schubert.PairExceptional

@[expose] public section

/-! # Rescale each input by its own diagonal one-parameter subgroup -/

noncomputable section
namespace Schubert.Staircase
open FrameMap Intrinsic FrameInputs Reindex

variable {k m s : ℕ} {a : Fin s → ℕ}

def scaleMap (k m : ℕ) (t : ℂ) (i : Fin s) :
    (Fin (k+m) → ℂ) →ₗ[ℂ] (Fin (k+m) → ℂ) where
  toFun x r := t^(i.val*r.val) * x r
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem scale_injective {t : ℂ} (ht : t ≠ 0) (i : Fin s) :
    Function.Injective (scaleMap k m t i) := by
  intro x y he
  funext r
  exact mul_left_cancel₀ (pow_ne_zero (i.val*r.val) ht) (congrFun he r)

def toAmbient (k m : ℕ) (t : ℂ) (i : Fin s) :
    (Fin (k+m) → ℂ) →ₗ[ℂ] Ambient ℂ (Fin k) (Fin m) :=
  (flatten k m).symm.toLinearMap.comp (scaleMap k m t i)

def power : TgtIdx (Fin k) (Fin m) a → ℕ
  | .inl (i,r) => i.val * (finSumFinEquiv (.inr r : Fin k ⊕ Fin m)).val
  | .inr (.inl (i,r)) => i.val * (finSumFinEquiv (.inl r : Fin k ⊕ Fin m)).val
  | .inr (.inr (.inl ⟨i,r,_⟩)) => i.val * (finSumFinEquiv (.inl r : Fin k ⊕ Fin m)).val
  | .inr (.inr (.inr ⟨i,r,_⟩)) => i.val * (finSumFinEquiv (.inr r : Fin k ⊕ Fin m)).val

abbrev Data (k m : ℕ) {s : ℕ} (a : Fin s → ℕ) :=
  Target ℂ (Fin k) (Fin m) (fun i => Fintype.card (Fin m) - a i)

def rescale (t : ℂ) (y : Data k m a) : Data k m a :=
  (tEquiv (a:=a)).symm (fun j => t ^ power (a:=a) j * tEquiv (a:=a) y j)

open Polynomial in
theorem dependent_countable (y : Data k m a)
    (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y)) :
    {t | ¬ AlgebraicIndependent ℚ (tEquiv (a:=a) (rescale (a:=a) t y))}.Countable := by
  let v : TgtIdx (Fin k) (Fin m) a → ℂ[X] :=
    fun j => X ^ power (a:=a) j * C (tEquiv (a:=a) y j)
  have eq (t : ℂ) : (fun j => eval t (v j)) = tEquiv (a:=a) (rescale (a:=a) t y) := by
    funext j
    simp [v,rescale]
    exact mul_comm _ _
  have h : AlgebraicIndependent ℚ v := by
    apply algebraicIndependent_iff.mpr
    intro P hp
    have he := Pair.eval_tuple v P 1
    have one : (fun j => eval 1 (v j)) = tEquiv (a:=a) y := by funext j;simp [v]
    rw [hp,eval_zero,one] at he
    exact hy.eq_zero_of_aeval_eq_zero P he.symm
  simpa only [eq] using Pair.countable_bad_parameters v h

theorem flattened_frame (y : Data k m a) (t : ℂ) (i : Fin s)
    (u : ℂ × (Fin (Fintype.card (Fin m) - a i) → ℂ)) :
    toAmbient k m t i (flatten k m (frame y i u)) =
    frame (rescale (a:=a) t y) i u := by
  rcases u with ⟨c,z⟩
  apply (flatten k m).injective
  change flatten k m ((flatten k m).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext r
  obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective r
  change t^_ * flatten k m _ _ = flatten k m _ _
  rw [flatten_apply,flatten_apply,Equiv.symm_apply_apply,frame_apply,frame_apply]
  let w := fun j : Fin k ⊕ Fin m => t ^ (i.val * (finSumFinEquiv j).val)
  have r1 (j) : (rescale (a:=a) t y).1 i j = w (.inr j) * y.1 i j := rfl
  have r2 (j) : (rescale (a:=a) t y).2.1 i j = w (.inl j) * y.2.1 i j := rfl
  have r3 (j l) : (rescale (a:=a) t y).2.2.1 i j l = w (.inl j) * y.2.2.1 i j l := rfl
  have r4 (j l) : (rescale (a:=a) t y).2.2.2 i j l = w (.inr j) * y.2.2.2 i j l := rfl
  cases r <;> simp [coord,r1,r2,r3,r4,w,Matrix.mulVec,dotProduct,
    mul_add,Finset.mul_sum,mul_left_comm,mul_comm]

theorem map_fixed (y : Data k m a) (t : ℂ) (i : Fin s) :
    (fixed y i).map (toAmbient k m t i) = planes (rescale (a:=a) t y) i := by
  rw [fixed,planes,planes,← LinearMap.range_comp,← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (flattened_frame y t i))

end Schubert.Staircase
