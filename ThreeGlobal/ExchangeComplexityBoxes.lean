module

public import ThreeGlobal.ExchangeComplexityRect
public import ThreeGlobal.ExchangeComplexityAtlas

/-!
# A lower bound on degree for a repeated-rectangle family

Make a rectangle by width-two steps. Two distinct outside corners
give two ways to add the next two single boxes. Complete to the
ambient rectangle by adding one cell at a time.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family
open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t u v b : ℕ} {x y z : Part k m}

theorem repeated (hu : u < k) (room : 2*b ≤ m) :
    0 < product (List.replicate b (rect k m u 2)) (rect k m u (2*b)) := by
  induction b with
  | zero =>
    simp [product_nil,rect_size hu (Nat.zero_le m)]
  | succ b ih =>
    rw [List.replicate_succ,Nat.mul_succ,split_one (Slice.factor k m)]
    rw [Nat.mul_succ] at room
    apply Finset.sum_pos' fun _ _ => Nat.zero_le _
    exact ⟨_,Finset.mem_univ _,Nat.mul_pos (ih (by omega)) (pair hu room)⟩

variable {i j : Fin k} {l : List (Part k m)}

theorem size_bump (a : Fits x i) : size (bump x i a) = size x + 1 := by
  have e (j : Fin k) : get (bump x i a) j = get x j + if j = i then 1 else 0 := by
    rw [raised]
    split
    · subst j; rfl
    simp
  simp only [size,e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

abbrev box (k m : ℕ) := rect k m 1 1

theorem one (hk : 1 < k) (hm : 0 < m) (a : Fits x i) :
    binary x (box k m) (bump x i a) = 1 := by
  apply Suffix.vertical (col k m 1)
  · rw [size_bump,rect_size hk hm,Nat.one_mul]
  all_goals
    intro j
    rw [raised]
    split
    · subst j; omega
    omega

theorem corner_move (a : Fits x i) (c : Fits x j) (ne : i ≠ j) : Fits (bump x i a) j := by
  constructor
  · rw [raised,ite_eq_right ne.symm]
    exact c.1
  intro p hp
  have h := c.2 p hp
  rw [raised,ite_eq_right ne.symm,raised]
  split
  · subst p; omega
  exact h

theorem diamond (hk : 1 < k) (hm : 0 < m) (a : Fits x i) (c : Fits x j) (ne : i ≠ j)
    (p : 0 < product l x) :
    2 ≤ product (box k m :: box k m :: l) (bump (bump x i a) j (corner_move a c ne)) := by
  let y := bump x i a
  let z := bump x j c
  let w := bump y j (corner_move a c ne)
  have diff : y ≠ z := by
    intro eq
    have h := congrArg (fun t => get t i) eq
    dsimp only [y,z] at h
    rw [raised,raised,ite_eq_left rfl,ite_eq_right ne] at h
    omega
  have eq : w = bump z i (corner_move c a ne.symm) := by
    apply get_injective
    funext d
    dsimp only [w,y,z]
    simp only [raised,ite_eq_right ne,ite_eq_right ne.symm]
    split_ifs <;> first | rfl | omega
  have step {i : Fin k} (hi : Fits x i) : 0 < product (box k m :: l) (bump x i hi) := by
    rw [split_one (Slice.factor k m)]
    apply Finset.sum_pos' fun _ _ => Nat.zero_le _
    exact ⟨x,Finset.mem_univ _,Nat.mul_pos p (by rw [one hk hm hi]; decide)⟩
  let f (z : Part k m) := product (box k m :: l) z * binary z (box k m) w
  have hy : 1 ≤ f y := by
    unfold f w
    rw [one hk hm,mul_one]
    exact step a
  have hz : 1 ≤ f z := by
    unfold f
    rw [eq,one hk hm,mul_one]
    exact step c
  rw [split_one (Slice.factor k m)]
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ ({y,z} : Finset (Part k m))))
  rw [Finset.sum_pair diff]
  exact Nat.add_le_add hy hz

theorem extend_one (room : size x < k*m) : ∃ i, Fits x i := by
  let s := Finset.univ.filter (fun i => get x i < m)
  have hit : s.Nonempty := by
    by_contra empty
    have small (i : Fin k) : get x i = m := le_antisymm (bound x i)
      (le_of_not_gt fun gt => empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩⟩)
    simp [size,small] at room
  let j := s.min' hit
  have lt := (Finset.mem_filter.mp (s.min'_mem hit)).2
  refine ⟨j,lt,fun i hi => ?_⟩
  have full : m ≤ get x i := le_of_not_gt fun gt =>
    hi.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩))
  exact lt.trans_le full

theorem finish (hk : 1 < k) (hm : 0 < m) (n : ℕ) (space : size x + n = k*m)
    (p : 2 ≤ product l x) : 2 ≤ degree (List.replicate n (box k m) ++ l) := by
  induction n generalizing x l with
  | zero =>
    rw [degree_correct,List.replicate_zero,List.nil_append,← rectangle_coefficient (Slice.factor k m),
      coefficient_eq (Slice.factor k m)]
    rwa [rectangle_of_size (show size x = k*m by omega)] at p
  | succ n ih =>
    obtain ⟨i,h⟩ := extend_one (x := x) (by omega)
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    refine ih (x := bump x i h) (by rw [size_bump]; omega) ?_
    rw [split_one (Slice.factor k m)]
    apply le_trans _ (Finset.single_le_sum (f := fun w => product l w * binary w (box k m)
      (bump x i h)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
    rwa [one hk hm h,mul_one]

def labelsIn (k m b : ℕ) : List (Part k m) :=
  List.replicate (k*m - 2*b*(k-3)) (box k m) ++ List.replicate b (rect k m (k-3) 2)

theorem large_degree (hk : 4 ≤ k) (hb : 0 < b) (wide : 2*b < m) :
    2 ≤ degree (labelsIn k m b) := by
  let x := rect k m (k-3) (2*b)
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨k-3,by omega⟩
  have hi : Fits x i := by
    constructor
    · unfold x; rw [rect_get wide.le]; split <;> omega
    intro a lt
    have : i.val = 0 := rfl
    omega
  have hj : Fits x j := by
    have : j.val = k-3 := rfl
    constructor
    · unfold x; rw [rect_get wide.le]; split <;> omega
    intro a lt
    unfold x
    rw [rect_get wide.le,rect_get wide.le]
    split_ifs <;> omega
  have ne : i ≠ j := by
    have : i.val = 0 := rfl
    have : j.val = k-3 := rfl
    omega
  have two := diamond (by omega) (by omega) hi hj ne (repeated (by omega) wide.le)
  have room : 2*b*(k-3) + 2 ≤ k*m := by
    have a := Nat.mul_le_mul_right (k-3) wide.le
    have e : k*m = m*(k-3) + 3*m := by
      conv_lhs => rw [show k = k-3+3 by omega]
      ring
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k*m-2*b*(k-3) by omega)
  rw [labelsIn,ht,Nat.add_comm 2 t,List.replicate_add,List.append_assoc]
  change 2 ≤ degree (List.replicate t (box k m) ++
    (box k m :: box k m :: List.replicate b (rect k m (k-3) 2)))
  exact finish (by omega) (by omega) t (by
    rw [size_bump,size_bump,rect_size (by omega) wide.le,Nat.mul_comm (k-3)]; omega) two

end ThreePlane.Compute.LR.Product.Atlas.Family
