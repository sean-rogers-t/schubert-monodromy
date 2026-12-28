module

public import ThreeGlobal.ExchangeLRProductComplete

/-!
# Weakening a nonvanishing Schubert product

At the last strict row of a pair of nested partitions, shorten that
row to the prescribed smaller length. The removed boxes form a single
horizontal strip. Factorization and Pieri propagate positivity to the
smaller label. Iterating in the presence of arbitrary other labels
gives componentwise downward closure.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Positive

open Product

variable {k m : ℕ} {x y : Part k m}

private theorem shorten (le : ∀ i, get x i ≤ get y i) (ne : x ≠ y) :
    ∃ u a : Part k m, (∀ i, get x i ≤ get u i) ∧ size u < size y ∧ binary u a y = 1 := by
  let D := Finset.univ.filter fun i => get x i < get y i
  have ex : D.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp (get_injective.ne ne)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (le i) h⟩⟩
  let r := D.max' ex
  have lt : get x r < get y r := (Finset.mem_filter.mp (D.max'_mem ex)).2
  have tail (j : Fin k) (h : r < j) : get y j = get x j := by
    refine le_antisymm (le_of_not_gt ?_) (le j)
    exact fun g => (D.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)).not_gt h
  let v (i : Fin k) := if i = r then get x i else get y i
  have lo (i : Fin k) : get x i ≤ v i := by
    unfold v
    split
    · exact le_rfl
    exact le i
  have hi (i : Fin k) : v i ≤ get y i := by
    unfold v
    split
    · exact le i
    exact le_rfl
  have step (i j : Fin k) (h : i < j) : get y j ≤ v i := by
    unfold v
    split
    next e => rw [tail j (e ▸ h)]; exact mono x h.le
    exact mono y h.le
  let u := ofRows v (fun i j h => by
    rcases h.eq_or_lt with e|e
    · exact e ▸ le_rfl
    exact (hi j).trans (step i j e)) (fun i => (hi i).trans (bound y i))
  have strict : size u < size y :=
    Finset.sum_lt_sum (fun i _ => hi i) ⟨r,Finset.mem_univ _,by
      change v r < get y r
      simpa [v] using lt⟩
  let d := get y r - get x r
  have ar : size u + d = size y := by
    have e (i : Fin k) : get u i + (if i = r then d else 0) = get y i := by
      change v i + _ = _
      by_cases h : i = r
      · subst i; simp [v,d,Nat.add_sub_of_le lt.le]
      simp [v,h]
    simpa only [size,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      using Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
        (fun i _ => e i)
  have ok : d ≤ m := (Nat.sub_le _ _).trans (bound y r)
  let z : Fin k := ⟨0,by have := r.isLt; omega⟩
  let a := ofRows (fun i : Fin k => if i.val = 0 then d else 0) (by
    intro i j h
    dsimp only
    split_ifs <;> omega)
    (fun i => by split; exact ok; exact Nat.zero_le m)
  have row : Row a := fun i h => ite_eq_right (show i.val ≠ 0 by omega)
  have sa : size a = d := by
    change (∑ i : Fin k, if i.val = z.val then d else 0) = d
    simp only [← Fin.ext_iff, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨u,a,lo,strict,?_⟩
  rw [binary_row _ _ _ row,sa,ite_eq_left (show Strip u d y from ⟨ar,hi,step⟩)]

private theorem head (l : List (Part k m)) (le : ∀ i, get x i ≤ get y i)
    (h : ∃ z, 0 < product (y :: l) z) : ∃ z, 0 < product (x :: l) z := by
  induction y using WellFounded.induction (measure (fun y : Part k m => size y)).wf with
  | h y ih =>
    obtain ⟨z,hz⟩ := h
    by_cases e : x = y
    · exact ⟨z,e.symm ▸ hz⟩
    obtain ⟨u,a,hu,lt,one⟩ := shorten le e
    have big : 0 < product (u :: a :: l) z := by
      rw [split_pair (Slice.factor k m)]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨y,Finset.mem_univ _,by rw [one,one_mul]; exact hz⟩
    have eq : product (u :: a :: l) z = product (a :: u :: l) z :=
      top_perm (.cons _ (.swap _ _ _))
    rw [eq,split_one (Slice.factor k m)] at big
    apply ih u lt hu
    by_contra! none
    have eq0 (w : Part k m) := Nat.eq_zero_of_le_zero (none w)
    simp only [eq0,zero_mul,Finset.sum_const_zero,lt_self_iff_false] at big

private theorem perm {l r : List (Part k m)} (p : l.Perm r)
    (h : ∃ z, 0 < product l z) : ∃ z, 0 < product r z := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [product,top_perm (.cons _ p.symm)]; exact hz⟩

private theorem aux {l r : List (Part k m)}
    (le : List.Forall₂ (fun x y => ∀ i, get x i ≤ get y i) l r) (q : List (Part k m))
    (h : ∃ z, 0 < product (r ++ q) z) : ∃ z, 0 < product (l ++ q) z := by
  induction le generalizing q with
  | nil => exact h
  | @cons x y l r hxy _ ih =>
    have g := head (r ++ q) hxy h
    exact perm List.perm_middle (ih (x :: q) (perm List.perm_middle.symm g))

theorem weaken {l r : List (Part k m)}
    (le : List.Forall₂ (fun x y => ∀ i, get x i ≤ get y i) l r)
    (h : ∃ z : Part k m, 0 < coefficient r z) : ∃ z : Part k m, 0 < coefficient l z := by
  simp only [coefficient_eq (Slice.factor k m)] at h ⊢
  simpa only [List.append_nil] using aux le [] (by simpa only [List.append_nil] using h)

end ThreePlane.Compute.LR.Positive
