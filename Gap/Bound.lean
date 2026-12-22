module

public import Gap.Corner
public import Gap.Rec
public import Gap.Sum

/-! # The Euler bound by simultaneous induction with a distinguished row -/

@[expose] public section
noncomputable section
namespace Schubert.KP.Gap
open Presentation Local Finset Room
open scoped Classical

variable {k m s p : ℕ} {x y w z : Shape k m} {i : Fin k}


variable {a : Fin (s+1) → ℕ}

abbrev tail (a : Fin (s+1) → ℕ) (l : Fin s) := a l.succ

def CornerBound (k m : ℕ) (a : Fin s → ℕ) : Prop :=
  ∀ (x w : Shape k m) (i : Fin k), Box x w i → Area x a → Prefix x a i.val →
    chi x a ≤ product a w (rect k m)

theorem least_fit {d : ℕ} (someFit : ∃ l : Fin k, l.val ≤ d ∧ Fits x y l) :
    ∃ l : Fin k, l.val ≤ d ∧ Fits x y l ∧ ∀ j : Fin k, j < l → ¬ Fits x y j := by
  let bag := univ.filter (fun l : Fin k => l.val ≤ d ∧ Fits x y l)
  have ne : bag.Nonempty := by
    obtain ⟨l,h,f⟩ := someFit
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,h,f⟩⟩
  let l := bag.min' ne
  obtain ⟨h,f⟩ := (mem_filter.mp (min'_mem bag ne)).2
  refine ⟨l,h,f,fun j lt fit => ?_⟩
  exact lt.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,by omega,fit⟩))

theorem charge (ha : Monotone a) (ar : Area x a) {d : ℕ} (pr : Prefix x a d)
    (ih : CornerBound k m (tail a)) (st : Step (a 0) x y) {l : Fin k} (hl : l.val ≤ d)
    (fit : Fits x y l) (ear : ∀ j : Fin k, j < l → ¬ Fits x y j) :
    First x y ∨ ∃ z, Paid (a 0) x y z ∧ chi y (tail a) ≤ product (tail a) z (rect k m) := by
  rcases first_or_later st ear with h | ⟨j,hj,lt⟩
  · exact .inl h
  obtain ⟨z,b,h⟩ := add_box st fit
  refine .inr ⟨z,⟨h,l,b,j,hj,lt.trans_le (b.step.1 _)⟩,ih y z l b (area_next ar st) ?_⟩
  exact shift_prefix st ha pr (by omega) ear

theorem reserve_or_paid (ha : Monotone a) (ar : Area x a) (bx : Box x w i)
    (pr : Prefix x a i.val) (ih : CornerBound k m (tail a)) (st : Step (a 0) x y) :
    (∃ z, Reserve (a 0) x w i y z ∧ chi y (tail a) ≤ product (tail a) z (rect k m)) ∨
    ∃ z, Paid (a 0) x y z ∧ chi y (tail a) ≤ product (tail a) z (rect k m) := by
  have ay := area_next ar st
  by_cases h : ∃ l : Fin k, l.val ≤ i.val ∧ Fits x y l
  · obtain ⟨l,hl,fit,ear⟩ := least_fit h
    rcases charge ha ar pr ih st hl fit ear with gr|e
    · obtain ⟨z,b,r⟩ := same_row st bx hl fit gr
      exact .inl ⟨z,r,ih y z i b ay (first_prefix st ha pr gr)⟩
    exact .inr e
  push Not at h
  have py : Prefix y (tail a) (i.val+1) :=
    shift_prefix st ha pr le_rfl (fun l ht => h l (by omega))
  let j : Fin k := ⟨i.val+1,prefix_lt ay py⟩
  obtain ⟨z,b,r⟩ := next_row st bx (h i le_rfl) (j:=j) rfl
  exact .inl ⟨z,r,ih y z j b ay py⟩

/-- If no earlier prefix is forced, the Euler difference is bounded by
the count after adding a box in any specified available row. -/
theorem corner_induction (k m : ℕ) (c : Fin s → ℕ) (hc : Monotone c) :
    CornerBound k m c := by
  induction s with
  | zero =>
    intro x w i b _ _
    exact chi_zero_box x w c i b
  | succ s ih =>
    intro x w i bx ar pr
    have ind := ih (tail c) (fun i j hij => hc (Fin.succ_le_succ_iff.mpr hij))
    let f := fun z => product (tail c) z (rect k m)
    have pos : ∀ z, 0 ≤ f z := fun _ => weight_nonneg _ _ _
    let R := Reserve (c 0) x w i
    let g (y : Shape k m) := ∑ z, if R y z then f z else 0
    have posg : ∀ y, 0 ≤ g y := by
      intro y
      exact sum_nonneg fun z _ => ite_nonneg (pos z) le_rfl
    have r : (∑ y, g y) ≤ product c w (rect k m) := by
      rw [product_succ,Matrix.mul_apply]
      exact reserve_bound (c 0) w f pos R (fun _ _ h => h.1) (reserve_unique _ _ _ _)
    rw [chi_step]
    apply sub_le_iff_le_add.mpr
    refine sum_bound (c 0) x (fun y => chi y (tail c)) f pos _ g posg r ?_
    intro y st
    rcases reserve_or_paid hc ar bx pr ind st with ⟨z,hz,b⟩|e
    · left
      refine b.trans ?_
      have u : (if R y z then f z else 0) ≤ g y :=
        single_le_sum (f:=fun l => if R y l then f l else 0)
          (fun l _ => ite_nonneg (pos l) le_rfl) (mem_univ z)
      rw [ite_eq_left (show R y z from hz)] at u
      exact u
    exact .inr e

/-- With all nontrivial prefix inequalities strict for the rotated complement,
the Euler difference is at most one. An arbitrary border is allowed. -/
theorem strict_induction (x : Shape k m) (c : Fin s → ℕ) (hc : Monotone c)
    (ar : Area x c) (pr : Prefix x c (k-1)) : chi x c ≤ 1 := by
  induction s generalizing x with
  | zero => exact chi_zero x c
  | succ s ih =>
    let f := fun z => product (tail c) z (rect k m)
    have pos : ∀ z, 0 ≤ f z := fun _ => weight_nonneg _ _ _
    let g (y : Shape k m) : ℤ := if Step (c 0) x y ∧ First x y then 1 else 0
    have posg : ∀ y, 0 ≤ g y := by intro y; unfold g; split <;> omega
    have r : (∑ y, g y) ≤ 1 := by
      by_cases h : ∃ y, Step (c 0) x y ∧ First x y
      · obtain ⟨y,st,gr⟩ := h
        rw [sum_eq_single_of_mem y (mem_univ _)]
        · exact le_of_eq (ite_eq_left ⟨st,gr⟩)
        intro z _ ne
        exact ite_eq_right fun hz => ne (first_unique hz.1 st hz.2 gr)
      push Not at h
      have e : ∀ y, g y = 0 := fun y => ite_eq_right fun u => h y u.1 u.2
      simp [e]
    have ha : Monotone (tail c) := fun _ _ hij => hc (Fin.succ_le_succ_iff.mpr hij)
    rw [chi_step]
    apply sub_le_iff_le_add.mpr
    refine sum_bound (c 0) x (fun y => chi y (tail c)) f pos 1 g posg r ?_
    intro y st
    have ay := area_next ar st
    have fit : ∃ l : Fin k, l.val ≤ k-1 ∧ Fits x y l := by
      by_contra! h
      have py : Prefix y (tail c) k :=
        shift_prefix st hc pr (by omega) (fun l h' => h l (by omega))
      exact (lt_irrefl k) (prefix_lt ay py)
    obtain ⟨l,hl,fl,ear⟩ := least_fit fit
    rcases charge hc ar pr (corner_induction k m (tail c) ha) st hl fl ear with gr|e
    · left
      unfold g
      rw [ite_eq_left ⟨st,gr⟩]
      exact ih y (tail c) ha ay (first_prefix st hc pr gr)
    exact .inr e

theorem bound (x : Shape k m) (c : Fin s → ℕ) (hc : Monotone c)
    (ar : (∑ i, x.val i) + (∑ j, c j) + 1 = k*m)
    (pr : ∀ t : ℕ, 0 < t → load (gap x) (k-t) ≤ load c (s-t)) :
    (H 1 * product c : Mat k m) x (rect k m) - excess c x (rect k m) ≤ 1 := by
  have hk : 0 < k := by
    by_contra! h
    have eq : k*m = 0 := by simp [Nat.eq_zero_of_le_zero h]
    omega
  exact strict_induction x c hc ar (fun t h => pr t (by omega))

end Schubert.KP.Gap
