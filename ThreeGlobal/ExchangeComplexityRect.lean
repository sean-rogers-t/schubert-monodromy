module

public import ThreeGlobal.ExchangeComplexitySuffixPieri

/-! A width-two rectangle is a maximal-width output of two equal columns. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family
open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t u v b : ℕ} {x y z : Part k m}

theorem column_bound (col : ∀ i, get y i ≤ 1) (h : 0 < binary y y z) (a : Fin k) :
    get z a ≤ 2 := by
  by_cases narrow : m ≤ 2
  · exact (bound z a).trans narrow
  have area := (binary_area h).symm
  let l := [dual z,y,y]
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
    have hor : Horizontal k (transpose m (get y)) (transpose m (get (dual z))) := hh
    let r : Fin m := ⟨1,by omega⟩
    let u : Fin m := ⟨2,by omega⟩
    have c := hor.2 r u (show (1:ℕ) < 2 by decide)
    rw [row r (by exact Nat.zero_lt_one),zero_add] at c
    have g := (lt_transpose_iff (mono (dual z)) a.rev u.rev).mp (a.rev.isLt.trans_le c)
    rw [get_dual,Fin.rev_rev,Fin.val_rev] at g
    have : u.val = 2 := rfl
    omega
  omega

theorem within (h : 0 < binary x y z) (i : Fin k) : get x i ≤ get z i := by
  have q : binary x y z = binary x (dual z) (dual y) := by
    change top [dual z,x,y] = top [dual (dual y),x,dual z]
    rw [dual_dual]
    exact top_perm (List.reverse_perm [dual z,x,y]).symm
  rw [q] at h
  by_contra! big
  have b := bound z i
  have bad : m < get x i + get (dual z) i.rev := by
    rw [get_dual,Fin.rev_rev]
    omega
  exact h.ne' (binary_obstructed (x := x) (y := dual z) i bad _)

def rect (k m u v : ℕ) : Part k m :=
  ofRows (fun i => if i.val < u then min v m else 0)
    (by intro i j h; dsimp only; split <;> split <;> omega) (by intro i; split <;> omega)

theorem rect_get (hv : v ≤ m) (i : Fin k) :
    get (rect k m u v) i = if i.val < u then v else 0 := by
  simp only [rect,get_ofRows,min_eq_left hv]

theorem rect_size (hu : u < k) (hv : v ≤ m) :
    size (rect k m u v) = u*v := by
  let a : Fin k := ⟨u,hu⟩
  have eq : Finset.univ.filter (fun i : Fin k => i.val < u) = Finset.Iio a := by
    ext i
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),Finset.mem_Iio]
    rfl
  simp only [size,rect_get hv,← Finset.sum_filter,eq,Finset.sum_const,Fin.card_Iio,
    smul_eq_mul,a]

theorem col (k m u : ℕ) (i : Fin k) : get (rect k m u 1) i ≤ 1 := by
  simp only [rect,get_ofRows]
  split <;> omega

theorem single_column (hu : u < k) (hv : v+1 ≤ m) :
    binary (rect k m u v) (rect k m u 1) (rect k m u (v+1)) = 1 := by
  apply Suffix.vertical (col k m u)
  · rw [rect_size hu (by omega),rect_size hu (by omega),rect_size hu hv]
    ring
  all_goals
    intro i
    rw [rect_get (by omega),rect_get (by omega)]
    split <;> omega

theorem pair (hu : u < k) (hv : v+2 ≤ m) :
    0 < binary (rect k m u v) (rect k m u 2) (rect k m u (v+2)) := by
  let a := rect k m u 1
  let x := rect k m u v
  let z := rect k m u (v+2)
  have fact := Slice.factor k m
  have pos : 0 < ∑ w : Part k m, binary x a w * binary w a z := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨rect k m u (v+1),Finset.mem_univ _,?_⟩
    dsimp only [x,a,z]
    rw [single_column hu (by omega),single_column hu hv]
    decide
  rw [associative fact] at pos
  obtain ⟨w,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have hit := Nat.pos_of_ne_zero nz
  have h : 0 < binary x w z := Nat.pos_of_mul_pos_left hit
  have q : 0 < binary a a w := Nat.pos_of_mul_pos_right hit
  have le (i : Fin k) : get w i ≤ get (rect k m u 2) i := by
    rw [rect_get (by omega)]
    split
    · exact column_bound (col k m u) q i
    next e =>
      rw [binary_comm] at h
      apply (within h i).trans
      unfold z
      rw [rect_get hv,ite_eq_right e]
  have sizes : size w = size (rect k m u 2) := by
    rw [binary_area q,rect_size hu (by omega)]
    rw [rect_size hu (by omega)]
    ring
  have eq := get_injective (funext fun i =>
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun j _ => le j).mp sizes i (Finset.mem_univ _))
  rw [← eq]
  exact h

end ThreePlane.Compute.LR.Product.Atlas.Family
