module

public import ThreeGlobal.ExchangeLRCreate

/-!
# Cancellation away from the desired partition

At the first row where `z` falls short of `y`, either choice for the
preceding row of the intermediate partition preserves interlacing.
Switching between these choices reverses the sign.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ} {y z v w : Part k m}

private theorem area (h : Choice y v) : size v + amount y v = size y := by
  apply Nat.add_sub_of_le
  apply Finset.sum_le_sum
  intro i _
  apply (h i).1.trans
  rw [tail]
  split
  · exact mono y (Nat.le_succ i.val)
  exact Nat.zero_le _

private theorem first_deficit (ne : z ≠ y) (eq : size y = size z) :
    ∃ j, get z j < get y j ∧ ∀ i, i < j → get y i ≤ get z i := by
  let S := Finset.univ.filter fun j => get z j < get y j
  have ex : S.Nonempty := by
    by_contra empty
    have le (j : Fin k) : get y j ≤ get z j :=
      le_of_not_gt fun h => empty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    apply ne
    apply get_injective
    funext j
    exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => le i)).mp eq j (Finset.mem_univ _)).symm
  refine ⟨S.min' ex,(Finset.mem_filter.mp (S.min'_mem ex)).2,?_⟩
  intro i hi
  exact le_of_not_gt fun h =>
    (not_le_of_gt hi) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

private theorem pivot (ne : z ≠ y) (c : Choice y v) (s : Strip v (amount y v) z) :
    ∃ i, 0 < tail y i ∧ tail y i ≤ get z i ∧ ∀ j, i < j → get z j < tail y i := by
  have eq := (area c).symm.trans s.1
  obtain ⟨⟨j,hj⟩,lt,first⟩ := first_deficit ne eq
  cases j with
  | zero =>
    exfalso
    apply (ne_of_lt (a := size z) (b := size y) ?_) eq.symm
    refine Finset.sum_lt_sum ?_ ⟨⟨0,hj⟩,Finset.mem_univ _,lt⟩
    rintro ⟨_|i,hi⟩ _
    · exact lt.le
    let r : Fin k := ⟨i,by omega⟩
    have e : tail y r = get y ⟨i+1,hi⟩ := dite_eq_left hi
    exact (s.2.2 r _ (Nat.lt_succ_self i)).trans ((c r).1.trans_eq e)
  | succ j =>
    let i : Fin k := ⟨j,by omega⟩
    have e : tail y i = get y ⟨j+1,hj⟩ := dite_eq_left hj
    refine ⟨i,?_⟩
    rw [e]
    exact ⟨Nat.zero_lt_of_lt lt, (mono y (Nat.le_succ j)).trans (first i (Nat.lt_succ_self j)),
      fun u hu => lt_of_le_of_lt (mono z (show j+1 ≤ u.val from hu)) lt⟩

private theorem partner {i : Fin k} (pos : 0 < tail y i) (le : tail y i ≤ get z i)
    (gap : ∀ j, i < j → get z j < tail y i)
    (c : Choice y v) (s : Strip v (amount y v) z) :
    ∃ w, (Choice y w ∧ Strip w (amount y w) z) ∧ get w i ≠ get v i ∧
      ∀ j, j ≠ i → get w j = get v j := by
  let a := if get v i = tail y i then tail y i - 1 else tail y i
  have ha : a ≤ tail y i ∧ tail y i ≤ a+1 ∧ a ≠ get v i := by
    dsimp only [a]
    split <;> omega
  let f := fun j => if j = i then a else get v j
  have upper (j) : f j ≤ get z j := by
    by_cases h : j = i
    · subst j
      exact (ite_eq_left rfl).trans_le (ha.1.trans le)
    exact (ite_eq_right h).trans_le (s.2.1 j)
  have lower (j u) (lt : j < u) : get z u ≤ f j := by
    by_cases h : j = i
    · subst j
      have := gap u lt
      exact le_trans (by omega : get z u ≤ a) (ite_eq_left rfl).symm.le
    exact (s.2.2 j u lt).trans_eq (ite_eq_right h).symm
  have ant : Antitone f := by
    intro j u h
    rcases h.eq_or_lt with e|lt
    · exact le_of_eq (congrArg f e.symm)
    exact (upper u).trans (lower j u lt)
  let w := ofRows f ant (fun j => (upper j).trans (bound z j))
  have at_i : get w i = a := ite_eq_left rfl
  have other (j) (h : j ≠ i) : get w j = get v j := ite_eq_right h
  have cw : Choice y w := by
    intro j
    by_cases h : j = i
    · subst j
      rw [at_i]
      exact ⟨ha.1,ha.2.1⟩
    rw [other j h]
    exact c j
  exact ⟨w,⟨cw,(area cw).trans ((area c).symm.trans s.1),upper,lower⟩,
    at_i.trans_ne ha.2.2,other⟩

private theorem sign_pair (cv : Choice y v) (cw : Choice y w) (i : Fin k)
    (diff : get w i ≠ get v i) (same : ∀ j, j ≠ i → get w j = get v j) :
    sign y v + sign y w = 0 := by
  have e : size v + get w i = size w + get v i := by
    have er : ∑ j ∈ Finset.univ.erase i, get w j = ∑ j ∈ Finset.univ.erase i, get v j :=
      Finset.sum_congr rfl fun j hj => same j (Finset.mem_erase.mp hj).1
    rw [size,size,← Finset.sum_erase_add _ (get v) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (get w) (Finset.mem_univ i),er]
    omega
  have a := cv i
  have b := cw i
  have av : size v ≤ ∑ j, tail y j := Finset.sum_le_sum fun j _ => (cv j).1
  have aw : size w ≤ ∑ j, tail y j := Finset.sum_le_sum fun j _ => (cw j).1
  unfold sign
  rcases lt_or_gt_of_ne diff with lt|gt
  · rw [show (∑ j, tail y j) - size w = (∑ j, tail y j) - size v + 1 by omega,
      pow_succ, mul_neg_one, add_neg_cancel]
  rw [show (∑ j, tail y j) - size v = (∑ j, tail y j) - size w + 1 by omega,
    pow_succ, mul_neg_one, neg_add_cancel]

theorem cancellation (y z : Part k m) (ne : z ≠ y) :
    ∑ v : Part k m, term y z v = 0 := by
  let S := Finset.univ.filter fun v => Choice y v ∧ Strip v (amount y v) z
  have ok (v) (h : v ∈ S) : Choice y v ∧ Strip v (amount y v) z := (Finset.mem_filter.mp h).2
  unfold term
  rw [← Finset.sum_filter]
  change ∑ v ∈ S, sign y v = 0
  obtain empty|⟨v,hv⟩ := S.eq_empty_or_nonempty
  · rw [empty,Finset.sum_empty]
  obtain ⟨i,pos,le,gap⟩ := pivot ne (ok v hv).1 (ok v hv).2
  have pair (x) (hx : x ∈ S) :
      ∃ w, w ∈ S ∧ get w i ≠ get x i ∧ ∀ j, j ≠ i → get w j = get x j := by
    obtain ⟨w,hw,h⟩ := partner pos le gap (ok x hx).1 (ok x hx).2
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,h⟩
  choose g mem diff same using pair
  refine Finset.sum_involution g ?_ ?_ mem ?_
  · exact fun x hx => sign_pair (ok x hx).1 (ok _ (mem x hx)).1 i (diff x hx) (same x hx)
  · exact fun x hx _ e => diff x hx (congrArg (fun t => get t i) e)
  intro x hx
  apply get_injective
  funext j
  by_cases h : j = i
  · subst j
    have a := (ok x hx).1 i
    have b := (ok _ (mem x hx)).1 i
    have c := (ok _ (mem _ (mem x hx))).1 i
    have d := diff x hx
    have e := diff _ (mem x hx)
    omega
  exact (same _ (mem x hx) j h).trans (same x hx j h)

end ThreePlane.Compute.LR.Product.Create
