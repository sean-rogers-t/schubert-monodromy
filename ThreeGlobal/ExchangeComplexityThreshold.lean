module

public import ThreeGlobal.ExchangeComplexityBoxes

/-!
# Exceed the bounded degree shortcut

The repeated rectangles leave the last three rows empty. Complete the
other rows, then make the last three lengths 2, 1, 0. Each increase by
(1, 1, 1) permits six orders of the three boxes. Seven such increases
already give a degree larger than the cutoff for the early certificate.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family

variable {k m b t : ℕ} {x y : Part k m} {i j q : Fin k} {l : List (Part k m)}

private theorem grow (hk : 1 < k) (hm : 0 < m) (a : Fits x i) :
    product l x ≤ product (box k m :: l) (bump x i a) := by
  rw [split_one (Slice.factor k m)]
  apply le_trans _ (Finset.single_le_sum (f := fun w => product l w * binary w (box k m)
    (bump x i a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  rw [one hk hm a,mul_one]

/-- A prescribed larger diagram can be reached without decreasing the coefficient. -/
theorem grow_to (hk : 1 < k) (hm : 0 < m) (le : ∀ i, get x i ≤ get y i) :
    product l x ≤ product (List.replicate (size y - size x) (box k m) ++ l) y := by
  have h : size x ≤ size y := Finset.sum_le_sum fun i _ => le i
  generalize e : size y - size x = n
  induction n generalizing x l with
  | zero =>
    have eq : x = y := by
      apply get_injective
      funext i
      apply le_antisymm (le i)
      apply le_of_not_gt
      intro lt
      have : size x < size y :=
        Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ i,lt⟩
      omega
    simp [eq]
  | succ n ih =>
    let s := Finset.univ.filter fun i => get x i < get y i
    have hit : s.Nonempty := by
      by_contra missed
      have : size y ≤ size x := Finset.sum_le_sum fun i _ => le_of_not_gt
        fun lt => missed ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩⟩
      omega
    let j := s.min' hit
    have lt : get x j < get y j := (Finset.mem_filter.mp (s.min'_mem hit)).2
    have fit : Fits x j := by
      refine ⟨lt.trans_le (bound y _),fun i hi => ?_⟩
      have eq : get y i ≤ get x i := le_of_not_gt fun small =>
        hi.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩))
      exact (lt.trans_le (mono y hi.le)).trans_le eq
    have bound' (i : Fin k) : get (bump x j fit) i ≤ get y i := by
      rw [raised]
      split
      · subst i; exact lt
      exact le i
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact (grow hk hm fit).trans (ih bound' (by rw [size_bump]; omega)
      (by rw [size_bump]; omega))

private theorem diamond_mul (hk : 1 < k) (hm : 0 < m) (a : Fits x i) (c : Fits x j) (ne : i ≠ j) :
    2 * product l x ≤ product (box k m :: box k m :: l) (bump (bump x i a) j (corner_move a c ne)) := by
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
  let f (z : Part k m) := product (box k m :: l) z * binary z (box k m) w
  have hy : product l x ≤ f y := by
    unfold f w
    rw [one hk hm,mul_one]
    exact grow hk hm a
  have hz : product l x ≤ f z := by
    unfold f
    rw [eq,one hk hm,mul_one]
    exact grow hk hm c
  rw [split_one (Slice.factor k m)]
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ ({y,z} : Finset (Part k m))))
  rw [Finset.sum_pair diff,two_mul]
  exact Nat.add_le_add hy hz

/-- Three available corners give six paths to the same diagram. -/
theorem three_corners (hk : 1 < k) (hm : 0 < m) (a : Fits x i) (c : Fits x j)
    (d : Fits x q) (ij : i ≠ j) (iq : i ≠ q) (jq : j ≠ q) :
    6 * product l x ≤ product (box k m :: box k m :: box k m :: l)
      (bump (bump (bump x i a) j (corner_move a c ij)) q
        (corner_move (corner_move a c ij) (corner_move a d iq) jq)) := by
  let u := bump (bump x i a) j (corner_move a c ij)
  let v := bump (bump x i a) q (corner_move a d iq)
  let w := bump (bump x j c) q (corner_move c d jq)
  let z := bump u q (corner_move (corner_move a c ij) (corner_move a d iq) jq)
  have zv : z = bump v j (corner_move (corner_move a d iq) (corner_move a c ij) jq.symm) := by
    apply get_injective
    funext r
    dsimp only [z,u,v]
    simp only [raised,ite_eq_right ij.symm,ite_eq_right iq.symm,ite_eq_right jq,ite_eq_right jq.symm]
    split_ifs <;> first | rfl | omega
  have zw : z = bump w i (corner_move (corner_move c d jq) (corner_move c a ij.symm) iq.symm) := by
    apply get_injective
    funext r
    dsimp only [z,u,w]
    simp only [raised,ite_eq_right ij,ite_eq_right ij.symm,ite_eq_right iq,ite_eq_right iq.symm,
      ite_eq_right jq.symm]
    split_ifs <;> first | rfl | omega
  have uv : u ≠ v := by
    intro eq
    have h := congrArg (fun t => get t j) eq
    dsimp only [u,v] at h
    simp [raised,jq] at h
  have uw : u ≠ w := by
    intro eq
    have h := congrArg (fun t => get t i) eq
    dsimp only [u,w] at h
    simp [raised,ij,iq] at h
  have vw : v ≠ w := by
    intro eq
    have h := congrArg (fun t => get t i) eq
    dsimp only [v,w] at h
    simp [raised,ij,iq] at h
  let f (t : Part k m) := product (box k m :: box k m :: l) t * binary t (box k m) z
  have hu : 2 * product l x ≤ f u := by
    unfold f z
    rw [one hk hm,mul_one]
    exact diamond_mul hk hm a c ij
  have hv : 2 * product l x ≤ f v := by
    unfold f
    rw [zv,one hk hm,mul_one]
    exact diamond_mul hk hm a d iq
  have hw : 2 * product l x ≤ f w := by
    unfold f
    rw [zw,one hk hm,mul_one]
    exact diamond_mul hk hm c d jq
  rw [split_one (Slice.factor k m)]
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ ({u,v,w} : Finset (Part k m))))
  rw [Finset.sum_insert (by simp [uv,uw]),Finset.sum_pair vw]
  omega

private def stair (k m t : ℕ) : Part k m :=
  ofRows (fun i => if i.val < k-3 then m else min m (t+(k-1-i.val)))
    (by intro i j h; dsimp only; split_ifs <;> omega)
    (by intro i; split <;> omega)

private theorem stair_get (r : Fin k) :
    get (stair k m t) r = if r.val < k-3 then m else min m (t+(k-1-r.val)) := rfl

private theorem stair_step (hk : 5 ≤ k) (room : t+3 ≤ m) :
    size (stair k m (t+1)) = size (stair k m t) + 3 ∧
    6 * product l (stair k m t) ≤ product (box k m :: box k m :: box k m :: l)
      (stair k m (t+1)) := by
  let i : Fin k := ⟨k-3,by omega⟩
  let j : Fin k := ⟨k-2,by omega⟩
  let q : Fin k := ⟨k-1,by omega⟩
  have vi : i.val = k-3 := rfl
  have vj : j.val = k-2 := rfl
  have vq : q.val = k-1 := rfl
  have fits (r : Fin k) (h : k-3 ≤ r.val) : Fits (stair k m t) r := by
    constructor
    · simp only [stair_get]
      split <;> omega
    intro p hp
    simp only [stair_get]
    split_ifs <;> omega
  have hi := fits i (by omega)
  have hj := fits j (by omega)
  have hq := fits q (by omega)
  have ij : i ≠ j := by omega
  have iq : i ≠ q := by omega
  have jq : j ≠ q := by omega
  have eq : stair k m (t+1) =
      bump (bump (bump (stair k m t) i hi) j (corner_move hi hj ij)) q
        (corner_move (corner_move hi hj ij) (corner_move hi hq iq) jq) := by
    apply get_injective
    funext r
    simp only [raised,ite_eq_right ij.symm,ite_eq_right iq.symm,ite_eq_right jq.symm]
    simp only [stair_get]
    split_ifs <;> omega
  rw [eq,size_bump,size_bump,size_bump]
  exact ⟨rfl,three_corners (by omega) (by omega) hi hj hq ij iq jq⟩

/-- The last three rows alone give an exponential degree bound in the width. -/
theorem exponential_degree (hk : 5 ≤ k) (hm : 2*b ≤ m) (wide : t+2 ≤ m) :
    6^t ≤ degree (labelsIn k m b) := by
  let x := rect k m (k-3) (2*b)
  let L := List.replicate b (rect k m (k-3) 2)
  have small (u : ℕ) (i : Fin k) : get x i ≤ get (stair k m u) i := by
    rw [stair_get]
    unfold x
    rw [rect_get hm]
    split <;> omega
  have sm (u : ℕ) : size x ≤ size (stair k m u) :=
    Finset.sum_le_sum fun i _ => small u i
  have chain (u : ℕ) (room : u+2 ≤ m) :
      6^u ≤ product (List.replicate (size (stair k m u) - size x) (box k m) ++ L)
        (stair k m u) := by
    induction u with
    | zero =>
      rw [pow_zero]
      exact le_trans (repeated (by omega) hm) (grow_to (by omega) (by omega) (small 0))
    | succ u ih =>
      let l := List.replicate (size (stair k m u) - size x) (box k m) ++ L
      obtain ⟨sz,inc⟩ := stair_step (l := l) (t := u) hk room
      have eq : size (stair k m (u+1)) - size x = 3 + (size (stair k m u) - size x) := by
        have := sm u
        omega
      rw [pow_succ',eq,List.replicate_add,List.append_assoc]
      exact (Nat.mul_le_mul_left 6 (ih (by omega))).trans inc
  have upper (i : Fin k) : get (stair k m t) i ≤ get (rectangle k m) i := bound _ _
  have last := (chain t wide).trans (grow_to (by omega) (by omega) upper)
  rw [← List.append_assoc,← List.replicate_add] at last
  have total : size (rectangle k m) - size (stair k m t) + (size (stair k m t) - size x)
      = k*m - 2*b*(k-3) := by
    have le : size (stair k m t) ≤ size (rectangle k m) :=
      Finset.sum_le_sum fun i _ => upper i
    have := sm t
    have eq : size x = 2*b*(k-3) := (rect_size (by omega) hm).trans (Nat.mul_comm ..)
    have := size_rectangle k m
    omega
  rw [total] at last
  rw [degree_correct,← rectangle_coefficient (Slice.factor k m),coefficient_eq (Slice.factor k m)]
  exact last

theorem threshold (hk : 5 ≤ k) (hm : k+2*b ≤ m) (wide : 9 ≤ m) :
    65536 < degree (labelsIn k m b) :=
  lt_of_lt_of_le (by decide : 65536 < 6^7) (exponential_degree hk (by omega) wide)

end ThreePlane.Compute.LR.Product.Atlas.Family
