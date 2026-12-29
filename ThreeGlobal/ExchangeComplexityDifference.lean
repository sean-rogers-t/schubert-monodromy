module

public import ThreeGlobal.ExchangeComplexityAtlas

/-! One subtraction freezes one more row on the inverse side of Pieri transport. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas

variable {k m : ℕ} {x p w y z : Part k m} {r i : Fin k}

def OpenAt (r : Fin k) (a : ℕ) (p w : Part k m) : Prop :=
  across p w ∧ ∀ j, a ≤ j.val → j < r → get w j = get p j

instance (r : Fin k) (a : ℕ) (p w : Part k m) : Decidable (OpenAt r a p w) := by
  unfold OpenAt; infer_instance

theorem released (hi : i < r) :
    OpenAt r i.val p w ↔ OpenAt r (i.val+1) p w ∧ get w i = get p i := by
  refine ⟨fun h => ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2 i le_rfl hi⟩,?_⟩
  rintro ⟨h,eq⟩
  refine ⟨h.1,fun j hj hj' => ?_⟩
  by_cases e : j = i
  · subst j; exact eq
  exact h.2 j (by omega) hj'

theorem moved (c : Cone y r p) (tail : ∀ j, r < j → get y j = 0)
    (hw : size w = size y) (hi : i < r) (ok : Fits p i) :
    OpenAt r (i.val+1) (bump p i ok) w ↔
      OpenAt r (i.val+1) p w ∧ get p i < get w i := by
  constructor
  · intro h
    have low (j) : get p j ≤ get w j := by
      apply le_trans _ (h.1.1 j)
      rw [raised]
      split
      next e => subst j; omega
      exact le_rfl
    refine ⟨⟨⟨low,?_⟩,?_⟩,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        let a : Fin k := ⟨i.val+1,hj⟩
        change get w a ≤ get p i
        have val : a.val = i.val+1 := rfl
        by_cases ar : a = r
        · rw [ar]
          exact (c.last_le tail hw low).trans ((mono y hi.le).trans (c.dominates _ hi))
        rw [h.2 a val.ge (by omega),raised,ite_eq_right (by omega)]
        exact mono p (by omega)
      simpa only [raised,ite_eq_right e] using h.1.2 j hj
    · intro j hj hr
      rw [h.2 j hj hr,raised,ite_eq_right (by omega)]
    have := h.1.1 i
    rw [raised,ite_eq_left rfl] at this
    exact this
  rintro ⟨h,lt⟩
  refine ⟨⟨fun j => ?_,fun j hj => ?_⟩,fun j hj hr => ?_⟩
  · rw [raised]
    split
    next e => subst j; exact lt
    exact h.1.1 j
  · apply (h.1.2 j hj).trans
    rw [raised]
    split
    next e => subst j; omega
    exact le_rfl
  rw [raised,ite_eq_right (by omega),h.2 j hj hr]

noncomputable def partialRow (x z : Part k m) (r : Fin k) (a : ℕ) (p : Part k m) :=
  ∑ w : Part k m, if OpenAt r a p w then binary w x z else 0

/-- The terms discarded by freezing i are exactly a neighboring sum.
This equality also certifies that subtraction in ℕ does not underflow. -/
theorem balance (c : Cone y r p) (tail : ∀ j, r < j → get y j = 0)
    (grade : size z = size y + size x) (hi : i < r) :
    partialRow x z r (i.val+1) p = partialRow x z r i.val p +
      if ok : Fits p i then partialRow x z r (i.val+1) (bump p i ok) else 0 := by
  split
  next ok =>
    unfold partialRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases pos : 0 < binary w x z
    · have sw : size w = size y := by have := binary_area pos; omega
      simp only [released hi,moved c tail sw hi ok]
      by_cases active : OpenAt r (i.val+1) p w
      · rcases (active.1.1 i).eq_or_lt with e|lt
        · simp [active,e]
        simp [active,lt,lt.ne']
      simp [active]
    simp [Nat.eq_zero_of_not_pos pos]
  next bad =>
    rw [Nat.add_zero]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [released hi]
    by_cases act : OpenAt r (i.val+1) p w
    · have e : get w i = get p i :=
        ((act.1.1 i).eq_or_lt.resolve_right (fun lt => bad (smaller act.1 lt))).symm
      simp [act,e]
    simp [act]

theorem collapse (tail : ∀ j, r < j → get y j = 0) (grade : size z = size y + size x) :
    partialRow x z r 0 (cut y r) = binary y x z := by
  rw [partialRow,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · apply ite_eq_left
    exact ⟨((strip_iff ..).mp (strip_cut tail)).2,fun j _ h => (ite_eq_left h).symm⟩
  intro w _ ne
  split
  next act =>
    apply Nat.eq_zero_of_not_pos
    intro pos
    have t : ∀ j, r < j → get w j = 0 := by
      intro j h
      have lt : r.val + 1 < k := by omega
      have e := (mono w (show (⟨r.val+1,lt⟩ : Fin k) ≤ j from h)).trans (act.1.2 r lt)
      simpa using e
    have eq (j : Fin k) (hj : j < r) : get w j = get y j := by
      rw [act.2 j (Nat.zero_le _) hj,get_cut,ite_eq_left hj]
    have cutEq : cut w r = cut y r := by
      apply get_injective
      funext j
      rw [get_cut,get_cut]
      split
      next hj => exact eq j hj
      rfl
    have s := (strip_cut t).1
    rw [cutEq] at s
    have := (strip_cut tail).1
    have u := binary_area pos
    apply ne
    apply get_injective
    funext j
    rcases lt_trichotomy j r with hj|hj|hj
    · exact eq j hj
    · subst j; omega
    rw [t _ hj,tail _ hj]
  rfl

end ThreePlane.Compute.LR.Product.Atlas
