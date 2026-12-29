module

public import ThreeGlobal.ExchangeComplexitySuffixPieri

/-!
# Remove full columns in either input

Multiplication by the full column has a unique output when there is room.
Associativity transfers its effect from an input to the output, or proves
vanishing when an output row is too short.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Det

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t : ℕ} {x y z : Part k m}

/-- The reverse vertical-strip bound. -/
theorem vertical_bound (col : ∀ i, get y i ≤ 1) (h : 0 < binary x y z) (a : Fin k) :
    get z a ≤ get x a + 1 := by
  have area := (binary_area h).symm
  let l := [dual z,x,y]
  have ar : (l.map size).sum = k*m := by
    have := size_dual_add z
    simp only [l,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
  let i : Fin 3 := 1
  let j : Fin 3 := 0
  let t : Fin 3 := 2
  have other (a : Fin l.length) (hi : a ≠ i) (hj : a ≠ j) (ht : a ≠ t) :
      ∀ r, transpose m (labels l a) r = 0 := by
    have c : ∀ u : Fin 3, u ≠ 1 → u ≠ 0 → u ≠ 2 → False := by decide
    exact (c a hi hj ht).elim
  have row (r : Fin m) (hr : 0 < r.val) : transpose m (get y) r = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun a ha =>
      (not_lt.mpr ((col a).trans hr)) (Finset.mem_filter.mp ha).2)
  have s := labels_shape ar
  have e := Opposite.triple ℚ (transpose_shape s) (i := i) (j := j) (t := t)
    (by decide) (by decide) (by decide) row other
  change 0 < top l at h
  rw [top,ite_eq_left ar,genericDegree,dual_degree ℚ s.size s.rows s.bound] at h
  replace h := h.trans_eq e
  split at h
  next hh =>
    have hor : Horizontal k (transpose m (get x)) (transpose m (get (dual z))) := hh
    by_contra! big
    have := bound z a
    let r : Fin m := ⟨get x a,by omega⟩
    let u : Fin m := ⟨get x a + 1,by omega⟩
    have c := hor.2 r u (Nat.lt_succ_self _)
    have ra : r.val = get x a := rfl
    have ua : u.val = get x a + 1 := rfl
    have q := mt (lt_transpose_iff (mono x) a r).mp (by omega)
    have g := (lt_transpose_iff (mono (dual z)) a.rev u.rev).mp (by
      rw [Fin.val_rev]
      omega)
    rw [get_dual,Fin.rev_rev,Fin.val_rev] at g
    omega
  omega

/-- Remove t columns from all rows, truncating short rows. -/
def drop (x : Part k m) (t : ℕ) : Part k m :=
  ofRows (fun i => get x i - t) (fun _ _ h => Nat.sub_le_sub_right (mono x h) _)
    (fun i => (Nat.sub_le _ _).trans (bound x i))

theorem dropped (i : Fin k) : get (drop x t) i = get x i - t := rfl

theorem drop_zero (x : Part k m) : drop x 0 = x :=
  get_injective (funext fun _ => dropped _)

theorem drop_add (x : Part k m) (a b : ℕ) : drop (drop x a) b = drop x (a+b) := by
  apply get_injective
  funext i
  simp only [dropped,Nat.sub_sub]

def column (k : ℕ) (hm : 0 < m) : Part k m :=
  ofRows (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => hm)

theorem col_get {hm : 0 < m} (i : Fin k) : get (column k hm) i = 1 := rfl

theorem increment (hm : 0 < m) (h : 0 < binary x (column k hm) z) (i : Fin k) :
    get z i = get x i + 1 := by
  have ub : ∀ j, get z j ≤ get x j + get (column k hm) j := by
    intro j
    rw [col_get]
    exact vertical_bound (fun u => (col_get u).le) h _
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun j _ => ub j).mp
    (by rw [Finset.sum_add_distrib]; exact binary_area h) i (Finset.mem_univ _)
  rwa [col_get] at eq

theorem shifted (hm : 0 < m) (hz : ∀ i, 1 ≤ get z i) :
    binary (drop z 1) (column k hm) z = 1 := by
  apply Suffix.vertical (fun u => (col_get u).le)
  · unfold size
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [dropped,col_get,Nat.sub_add_cancel (hz i)]
  · intro i
    rw [dropped]
    exact Nat.sub_le ..
  intro i
  rw [dropped,Nat.sub_add_cancel (hz i)]

theorem remove_one (hm : 0 < m) (hx : ∀ i, 1 ≤ get x i) (y z : Part k m) :
    binary y x z =
      if ∀ i, 1 ≤ get z i then binary y (drop x 1) (drop z 1) else 0 := by
  have e := associative (Slice.factor k m) y (drop x 1) (column k hm) z
  conv_rhs at e => rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
    (fun v _ ne => by
      have zero : binary (drop x 1) (column k hm) v = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro p
        exact ne (get_injective (funext fun i => by
          rw [increment hm p,dropped,Nat.sub_add_cancel (hx i)]))
      rw [zero,Nat.zero_mul])]
  rw [shifted hm hx,Nat.one_mul] at e
  rw [← e]
  split
  next hz =>
    rw [Finset.sum_eq_single_of_mem (drop z 1) (Finset.mem_univ _),shifted hm hz,Nat.mul_one]
    intro w _ ne
    have zero : binary w (column k hm) z = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      exact ne (get_injective (funext fun i => by
        rw [dropped,increment hm p,Nat.add_sub_cancel]))
    rw [zero,Nat.mul_zero]
  next hz =>
    apply Finset.sum_eq_zero
    intro w _
    have zero : binary w (column k hm) z = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      exact hz (fun i => by rw [increment hm p]; omega)
    rw [zero,Nat.mul_zero]

/-- The number of initial full columns. -/
def base (x : Part k m) : ℕ :=
  if h : 0 < k then get x ⟨k-1,by omega⟩ else 0

theorem base_le (x : Part k m) (i : Fin k) : base x ≤ get x i := by
  have := i.isLt
  rw [base,dite_eq_left (show 0 < k by omega)]
  exact mono x (show i.val ≤ k-1 by omega)

theorem base_drop (x : Part k m) (t : ℕ) : base (drop x t) = base x - t := by
  unfold base
  split
  · exact dropped _
  exact (Nat.zero_sub _).symm

theorem remove (ht : t ≤ base x) (y z : Part k m) :
    binary y x z =
      if t ≤ base z then binary y (drop x t) (drop z t) else 0 := by
  induction t generalizing x z with
  | zero =>
    simp only [drop_zero,Nat.zero_le,ite_true]
  | succ t ih =>
    have hk : 0 < k := by
      by_contra h
      rw [base,dite_eq_right h] at ht
      omega
    let j : Fin k := ⟨k-1,by omega⟩
    have hm : 0 < m := lt_of_lt_of_le (by omega : 0 < t+1)
      ((ht.trans (base_le x j)).trans (bound x j))
    have eq : (∀ i, 1 ≤ get z i) ↔ 1 ≤ base z := by
      refine ⟨fun h => ?_,fun h i => h.trans (base_le z i)⟩
      rw [base,dite_eq_left hk]
      exact h _
    rw [remove_one hm (fun i => le_trans (by omega : 1 ≤ t+1) (ht.trans (base_le x i))),
      if_congr eq rfl rfl,ih (x := drop x 1) (by rw [base_drop]; omega),
      base_drop,drop_add,drop_add,Nat.add_comm 1 t]
    split_ifs <;> first | rfl | omega

theorem normalize (x y z : Part k m) :
    binary x y z = if base x + base y ≤ base z then
      binary (drop x (base x)) (drop y (base y)) (drop z (base x + base y)) else 0 := by
  rw [binary_comm,remove (x := x) le_rfl,binary_comm y,remove (x := y) le_rfl,
    base_drop,drop_add]
  split_ifs <;> first | rfl | omega

end ThreePlane.Compute.LR.Product.Atlas.Det
