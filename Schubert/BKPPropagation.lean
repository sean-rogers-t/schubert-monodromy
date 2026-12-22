module

public import Schubert.BKPLocal
public import Schubert.BKPSum

/-!
# Propagating a marked box below an unfinished row

Mark a box if some row above it is still short of the width bound.
In the horizontal case the topmost touched row has the same weight
on both sides. Each remaining row can lose at most one. In the
conflict case a marked upper box gives a marked lower box.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation Finset Local
open scoped Classical

variable {k m s p : ℕ} {x y : Shape k m}

/-- Is some strictly earlier row still unfinished? -/
def flagWeight (x : Shape k m) (i : ℤ) : ℤ :=
  if ∃ a : Fin k, (a.val : ℤ) < i ∧ x.val a < m then 1 else 0

def U : Mat k m := Matrix.of fun x y =>
  if Step 1 x y then flagWeight x (wt x y) else 0

private theorem flagWeight_eq (i : Fin k)
    (he : ∀ a, a < i → x.val a = y.val a) :
    flagWeight x i.val = flagWeight y i.val := by
  have iff : (∃ a : Fin k, (a.val : ℤ) < i.val ∧ x.val a < m) ↔
      (∃ a : Fin k, (a.val : ℤ) < i.val ∧ y.val a < m) := by
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    rw [he a (by omega)]
  simp only [flagWeight,iff]

theorem U_target (x y : Shape k m) :
    U x y = if Step 1 x y then flagWeight y (wt x y) else 0 := by
  simp only [U,Matrix.of_apply]
  split
  next h =>
    obtain ⟨i,hi⟩ := box_of_step h
    rw [hi.weight]
    exact flagWeight_eq i (fun a ha => (hi.same ha.ne).symm)
  rfl

theorem U_rect (x : Shape k m) : U x (rect k m) = 0 := by
  simp [U_target,flagWeight,rect]

theorem U_front (p : ℕ) (x y : Shape k m) :
    (U * H p : Mat k m) x y = ∑ z ∈ front p x y, flagWeight x (wt x z) := by
  rw [Matrix.mul_apply,front,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step 1 x z <;> by_cases b : Step p z y <;> simp [U,H,a,b]

theorem U_back (p : ℕ) (x y : Shape k m) :
    (H p * U : Mat k m) x y = ∑ z ∈ back p x y, flagWeight y (wt z y) := by
  rw [Matrix.mul_apply,back,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : Step p x z <;> by_cases b : Step 1 z y <;> simp [U_target,H,a,b]

private theorem horizontal_bound (h : Ready p x y) :
    ∑ i ∈ rows x y, flagWeight x i.val ≤
      (rows x y).card - 1 + ∑ i ∈ rows x y, flagWeight y i.val := by
  have hr : (rows x y).Nonempty := by
    by_contra! hn
    have le : ∑ a, y.val a ≤ ∑ a, x.val a := by
      apply sum_le_sum
      intro a _
      by_contra! ha
      exact notMem_empty a (hn ▸ (show a ∈ rows x y from mem_filter.mpr ⟨mem_univ _,ha⟩))
    have := h.2
    omega
  let i := (rows x y).min' hr
  have hi : i ∈ rows x y := min'_mem _ _
  have same : flagWeight x i.val = flagWeight y i.val := by
    apply flagWeight_eq
    intro a ha
    refine le_antisymm (h.1 a) (le_of_not_gt fun gt => ?_)
    exact ha.not_ge (min'_le (rows x y) a (mem_filter.mpr ⟨mem_univ _,gt⟩))
  have bound : ∑ a ∈ (rows x y).erase i, (flagWeight x a.val - flagWeight y a.val)
      ≤ ∑ _ ∈ (rows x y).erase i, (1 : ℤ) := by
    apply sum_le_sum
    intro a _
    unfold flagWeight
    split <;> split <;> omega
  rw [sum_sub_distrib,sum_const,card_erase_of_mem hi,nsmul_eq_mul,mul_one] at bound
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun a => flagWeight y a.val) hi,same]
  have := card_pos.mpr hr
  omega

private theorem conflict_bound {i j : Fin k} (hij : i < j) (hi : i ∈ firstRows x y) :
    flagWeight x i.val ≤ flagWeight y j.val := by
  unfold flagWeight
  split
  next h =>
    obtain ⟨a,ha,lt⟩ := h
    have ai : a < i := by omega
    have v := (mem_first.mp hi).2 a i ai
    rw [delta_of_ne ai.ne,add_zero] at v
    rw [ite_eq_left ⟨i,by omega,v.trans_lt lt⟩]
  split <;> omega

/-- The excess weight pays for every mark lost across one strip. -/
theorem propagate_step (p : ℕ) (x y : Shape k m) :
    (U * H p : Mat k m) x y ≤ (E p + H p * U : Mat k m) x y := by
  rw [U_front,Matrix.add_apply,U_back]
  by_cases h : Ready p x y
  · rw [front_sum h (flagWeight x),back_sum h (flagWeight y)]
    by_cases hor : ∀ a b, a < b → y.val b ≤ x.val a
    · obtain ⟨fr,ba⟩ := horizontal_rows hor
      have step : Step (p+1) x y := ⟨h.1,hor,h.2⟩
      rw [fr,ba,E,Matrix.of_apply,ite_eq_left step]
      exact horizontal_bound h
    have no : ¬Step (p+1) x y := fun s => hor s.2.1
    rw [E,Matrix.of_apply,ite_eq_right no,zero_add]
    push Not at hor
    obtain ⟨i,j,hij,bad⟩ := hor
    by_cases choice : (firstRows x y).Nonempty ∨ (lastRows x y).Nonempty
    · obtain ⟨fr,ba,_⟩ := conflict_rows hij bad choice
      rw [fr,ba,sum_singleton,sum_singleton]
      exact conflict_bound hij (by rw [fr]; exact mem_singleton_self i)
    push Not at choice
    simp [choice.1,choice.2]
  have no : ¬Step (p+1) x y := fun s => h ⟨s.1,s.2.2⟩
  have fr : front p x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hz => h (front_ready hz))
  have ba : back p x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hz => h (back_ready hz))
  simp [fr,ba,E,no]

theorem defect_nonneg (p : ℕ) (x y : Shape k m) :
    0 ≤ (E p + H p * U - U * H p : Mat k m) x y := by
  rw [Matrix.sub_apply]
  exact sub_nonneg.mpr (propagate_step p x y)

private theorem H_nonneg (p : ℕ) (x y : Shape k m) : 0 ≤ H p x y := by
  simp only [H,Matrix.of_apply]
  split <;> omega

private theorem product_nonneg (b : Fin s → ℕ) (x y : Shape k m) :
    0 ≤ product b x y := by
  induction s generalizing x with
  | zero =>
    rw [product_zero,Matrix.one_apply]
    split <;> omega
  | succ s ih =>
    rw [product_succ,Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (H_nonneg _ _ _) (ih _ z)

/-- Every initial mark is accounted for by an excess step,
since no marked box can finish the rectangle. -/
theorem propagate (b : Fin s → ℕ) (x : Shape k m) :
    (U * product b : Mat k m) x (rect k m) ≤ excess b x (rect k m) := by
  induction s generalizing x with
  | zero => simp [product_zero,excess,U_rect]
  | succ s ih =>
    let c := fun i : Fin s => b i.succ
    rw [product_succ,← mul_assoc,excess]
    calc
      _ ≤ ((E (b 0) + H (b 0) * U) * product c : Mat k m) x (rect k m) := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (propagate_step _ _ _) (product_nonneg c _ _)
      _ ≤ _ := by
        rw [add_mul,mul_assoc,Matrix.add_apply,Matrix.add_apply]
        refine add_le_add le_rfl ?_
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih c z) (H_nonneg _ _ _)

end Schubert.KP
