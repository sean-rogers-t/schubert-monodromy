module

public import Schubert.BKPLocalBox

@[expose] public section

/-! # Evaluating the four matrix products by row sums -/

noncomputable section
namespace Schubert.KP.Local
open Presentation Finset
open scoped Classical

variable {k m p : ℕ} {x y : Shape k m}

theorem front_sum (h : Ready p x y) (w : ℤ → ℤ) :
    ∑ z ∈ front p x y, w (wt x z) = ∑ i ∈ firstRows x y, w i.val := by
  choose row mem box using fun (z : Shape k m) (hz : z ∈ front p x y) => front_box hz
  refine sum_bij row mem ?_ ?_ (fun z hz => congrArg w (box z hz).weight)
  · intro u hu v hv e
    have eq := box u hu
    rw [e] at eq
    exact eq.right_unique (box v hv)
  intro i hi
  obtain ⟨z,hz,he⟩ := first_shape h hi
  exact ⟨z,hz,(box z hz).row_unique he⟩

theorem back_sum (h : Ready p x y) (w : ℤ → ℤ) :
    ∑ z ∈ back p x y, w (wt z y) = ∑ i ∈ lastRows x y, w i.val := by
  choose row mem box using fun (z : Shape k m) (hz : z ∈ back p x y) => back_box hz
  refine sum_bij row mem ?_ ?_ (fun z hz => congrArg w (box z hz).weight)
  · intro u hu v hv e
    have eq := box u hu
    rw [e] at eq
    exact eq.left_unique (box v hv)
  intro i hi
  obtain ⟨z,hz,he⟩ := last_shape h hi
  exact ⟨z,hz,(box z hz).row_unique he⟩

theorem front_count (p : ℕ) (x y : Shape k m) :
    (H 1 * H p : Mat k m) x y = ∑ _ ∈ front p x y, (1 : ℤ) := by
  rw [Matrix.mul_apply,front,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step 1 x z <;> by_cases b : Step p z y <;> simp [H,a,b]

theorem back_count (p : ℕ) (x y : Shape k m) :
    (H p * H 1 : Mat k m) x y = ∑ _ ∈ back p x y, (1 : ℤ) := by
  rw [Matrix.mul_apply,back,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step p x z <;> by_cases b : Step 1 z y <;> simp [H,a,b]

theorem front_weight (p : ℕ) (x y : Shape k m) :
    (W * H p : Mat k m) x y = ∑ z ∈ front p x y, wt x z := by
  rw [Matrix.mul_apply,front,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step 1 x z <;> by_cases b : Step p z y <;> simp [W,H,a,b,wt]

theorem back_weight (p : ℕ) (x y : Shape k m) :
    (H p * W : Mat k m) x y = ∑ z ∈ back p x y, wt z y := by
  rw [Matrix.mul_apply,back,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step p x z <;> by_cases b : Step 1 z y <;> simp [W,H,a,b,wt]

theorem front_size (h : Ready p x y) :
    (H 1 * H p : Mat k m) x y = ((firstRows x y).card : ℤ) := by
  rw [front_count]
  simpa using front_sum h (fun _ => 1)

theorem back_size (h : Ready p x y) :
    (H p * H 1 : Mat k m) x y = ((lastRows x y).card : ℤ) := by
  rw [back_count]
  simpa using back_sum h (fun _ => 1)

theorem front_value (h : Ready p x y) :
    (W * H p : Mat k m) x y = ∑ i ∈ firstRows x y, (i.val : ℤ) := by
  rw [front_weight]
  exact front_sum h id

theorem back_value (h : Ready p x y) :
    (H p * W : Mat k m) x y = ∑ i ∈ lastRows x y, (i.val : ℤ) := by
  rw [back_weight]
  exact back_sum h id

end Schubert.KP.Local
