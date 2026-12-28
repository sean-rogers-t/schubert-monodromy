module

public import ThreeGlobal.ExchangeLRProductAlgebra

/-!
# A triangular order for removing the last row

Each box is charged its one-based row number. Removing a nonempty
row strictly decreases this sum. When the same number of boxes is
reinserted as a horizontal strip, no box can go below the deleted row.
Unless the original partition is recovered, some box has moved higher,
and the sum again strictly decreases.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

def level (x : Part k m) := ∑ i : Fin k, (i.val+1) * get x i

abbrev Row (x : Part k m) : Prop := ∀ i : Fin k, 0 < i.val → get x i = 0

def support (x : Part k m) := Finset.univ.filter fun i => 0 < get x i

private theorem lower_exists {x : Part k m} (h : ¬ Row x) :
    ∃ i : Fin k, 0 < i.val ∧ i ∈ support x := by
  unfold Row at h
  push Not at h
  obtain ⟨i,hi,ne⟩ := h
  exact ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero ne⟩⟩

def last (x : Part k m) (h : ¬ Row x) : Fin k :=
  (support x).max' (by obtain ⟨i,_,hi⟩ := lower_exists h; exact ⟨i,hi⟩)

theorem last_pos {x : Part k m} (h : ¬ Row x) : 0 < get x (last x h) :=
  (Finset.mem_filter.mp ((support x).max'_mem _)).2

theorem after_last {x : Part k m} (h : ¬ Row x) (i : Fin k)
    (lt : last x h < i) : get x i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro e
  exact (not_lt_of_ge ((support x).le_max' i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))) lt

/-- Keep precisely the rows above `r`. -/
def cut (x : Part k m) (r : Fin k) : Part k m :=
  ofRows (fun i => if i < r then get x i else 0)
    (by
      intro i j le
      dsimp only
      by_cases h : j < r
      · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt le h)]
        exact mono x le
      rw [ite_eq_right h]
      exact Nat.zero_le _)
    (fun i => by split; exact bound x i; exact Nat.zero_le _)

@[simp] theorem get_cut (x : Part k m) (r i : Fin k) :
    get (cut x r) i = if i < r then get x i else 0 := rfl

theorem cut_le (x : Part k m) (r i : Fin k) : get (cut x r) i ≤ get x i := by
  rw [get_cut]
  split <;> simp

theorem level_cut {x : Part k m} {r : Fin k} (h : 0 < get x r) :
    level (cut x r) < level x := by
  refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (cut_le x r i))
    ⟨r,Finset.mem_univ _,?_⟩
  rw [get_cut, ite_eq_right (lt_irrefl _), Nat.mul_zero]
  exact Nat.mul_pos (by omega) h

theorem strip_cut {x : Part k m} {r : Fin k} (tail : ∀ i, r < i → get x i = 0) :
    Strip (cut x r) (get x r) x := by
  refine ⟨?_,cut_le x r,?_⟩
  · have eq (i : Fin k) :
        get (cut x r) i + (if i = r then get x r else 0) = get x i := by
      rcases lt_trichotomy i r with h|h|h
      · simp [h,h.ne]
      · subst i; simp
      simp [not_lt_of_ge h.le,h.ne',tail _ h]
    have e := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
      (fun i _ => eq i)
    simpa only [size, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using e
  intro i j lt
  rw [get_cut]
  split
  · exact mono x lt.le
  next h => rw [tail j (by omega)]

private def saving (r : Fin k) (x : Part k m) := ∑ i : Fin k, (r.val - i.val) * get x i

private theorem saving_add {x : Part k m} {r : Fin k}
    (tail : ∀ i, r < i → get x i = 0) :
    saving r x + level x = (r.val+1) * size x := by
  rw [saving, level, ← Finset.sum_add_distrib, size, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : r < i
  · simp [tail i h]
  rw [← Nat.add_mul, show r.val - i.val + (i.val+1) = r.val+1 by omega]

private theorem earlier {x z : Part k m} {r : Fin k}
    (tail : ∀ i, r < i → get x i = 0)
    (strip : Strip (cut x r) (get x r) z) (ne : z ≠ x) :
    ∃ i, i < r ∧ get x i < get z i := by
  by_contra! bad
  have same (i : Fin k) (hi : i ≠ r) : get x i = get z i := by
    rcases lt_or_gt_of_ne hi with h | h
    · have b := strip.2.1 i
      rw [get_cut,ite_eq_left h] at b
      exact le_antisymm b (bad i h)
    have b := strip.2.2 _ _ h
    rw [get_cut,ite_eq_right (lt_irrefl _)] at b
    exact (tail i h).trans (Nat.eq_zero_of_le_zero b).symm
  have e : size x = size z := (strip_cut tail).1.symm.trans strip.1
  have f : ∑ i ∈ Finset.univ.erase r, get x i = ∑ i ∈ Finset.univ.erase r, get z i :=
    Finset.sum_congr rfl fun i hi => same _ (Finset.mem_erase.mp hi).1
  rw [size, size, ← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add _ (get z) (Finset.mem_univ r),f] at e
  apply ne
  apply get_injective
  funext i
  by_cases hi : i = r
  · subst i; omega
  exact (same i hi).symm

theorem level_strip {x z : Part k m} {r : Fin k}
    (tail : ∀ i, r < i → get x i = 0)
    (strip : Strip (cut x r) (get x r) z) (ne : z ≠ x) : level z < level x := by
  obtain ⟨i,hi,lt⟩ := earlier tail strip ne
  have othertail (j : Fin k) (h : r < j) : get z j = 0 := by
    have b := strip.2.2 _ _ h
    simpa using b
  have lower : saving r x < saving r z := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · by_cases e : j < r
      · have b := strip.2.1 j
        rw [get_cut,ite_eq_left e] at b
        exact Nat.mul_le_mul_left _ b
      rw [show r.val - j.val = 0 by omega]
      simp
    exact Nat.mul_lt_mul_of_pos_left lt (by omega)
  have e : size x = size z := (strip_cut tail).1.symm.trans strip.1
  have a := saving_add tail
  have b := saving_add othertail
  rw [e] at a
  omega

end ThreePlane.Compute.LR.Product
