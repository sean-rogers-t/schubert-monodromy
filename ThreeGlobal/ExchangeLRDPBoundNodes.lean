module

public import ThreeGlobal.ExchangeLRDPBoundCandidates

/-!
# All nodes of a reverse traversal

The count includes the initial call, calls that return no solutions,
and the leaf calls that emit assignments. At each depth the total
weight of the nodes is bounded by the weight of the root. Summing
over depths contributes the factor `bs.length + 1`.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open Choices

/-- Recursive invocations of `Choices.paths` including the root.
The accumulator changes the returned paths but never the branching. -/
def nodes : List Choices.Rule → ℤ → ℕ
  | [], _ => 1
  | b :: bs, z => ((interval (b.bounds z)).map (nodes bs)).sum + 1

private theorem branches_le {xs : List ℤ} {f g : ℤ → ℕ} {m : ℕ}
    (h : ∀ x ∈ xs, f x ≤ m * g x) :
    (xs.map f).sum ≤ m * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add p (ih q)

variable {bs : List Choices.Rule} {v z : ℤ}

/-- In particular, each complete assignment contributes one node. -/
theorem paths_le_nodes (bs : List Choices.Rule) (z : ℤ) (acc : List ℤ) :
    (paths bs z acc).length ≤ nodes bs z := by
  induction bs generalizing z acc with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [paths,List.length_flatMap,nodes]
    apply Nat.le_succ_of_le
    simpa only [one_mul] using branches_le
      (xs := interval (b.bounds z)) (f := fun x => (paths bs x (x :: acc)).length)
      (g := nodes bs) (m := 1) (fun x _ => by rw [one_mul]; exact ih x _)

theorem forward_length (bs : List Choices.Rule) : (forward bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [forward,List.length_cons,ih]

theorem Sparse.Chain.nodes_le (h : Sparse.Chain bs v) (hz : 0 ≤ z) :
    nodes bs z ≤ (bs.length+1) * (z.toNat + v.toNat).choose v.toNat := by
  induction h generalizing z with
  | nil => simp [nodes]
  | @cons b bs u v e tail ih =>
    let f := fun x : ℤ => (x.toNat + u.toNat).choose u.toNat
    have child (x : ℤ) (hx : x ∈ interval (b.bounds z)) : nodes bs x ≤ (bs.length+1) * f x :=
      ih (e.nonneg.trans ((b.allows_iff x z).mp ⟨hz,(mem_interval _ _).mp hx⟩).2.1)
    have sum := e.count tail.nonneg hz f (fun _ _ => le_rfl)
    rw [nodes,List.length_cons,Nat.succ_mul (bs.length+1)]
    exact Nat.add_le_add ((branches_le child).trans (Nat.mul_le_mul_left _ sum))
      (Nat.choose_pos (by omega))

theorem Bands.Chain.nodes_le (h : Bands.Chain bs v) (hz : 0 ≤ z ∧ z ≤ v) :
    nodes bs z ≤ (bs.length+1) * v.toNat.choose z.toNat := by
  induction h generalizing z with
  | nil => rw [show z = 0 by omega]; simp [nodes]
  | @cons b bs u v e tail ih =>
    let f := fun x : ℤ => u.toNat.choose x.toNat
    have child (x : ℤ) (hx : x ∈ interval (b.bounds z)) : nodes bs x ≤ (bs.length+1) * f x := by
      have g := (b.allows_iff x z).mp ⟨hz.1,(mem_interval _ _).mp hx⟩
      exact ih ⟨e.nonneg.trans g.2.1,g.2.2.1.trans e.cap⟩
    have sum := e.count tail.nonneg hz.1 f (fun _ _ => le_rfl)
    rw [nodes,List.length_cons,Nat.succ_mul (bs.length+1)]
    exact Nat.add_le_add ((branches_le child).trans (Nat.mul_le_mul_left _ sum))
      (Nat.choose_pos (Int.toNat_le_toNat hz.2))

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι : Type} {n : ℕ} {r c w : VectorZ ι n}

/-- Nodes of the search as called by `Choices.arm`, after propagation. -/
def armNodes (f : ArmArrow ι n → Choices.Rule) (z : ℤ) (i : ι) : ℕ :=
  nodes (forward (List.ofFn (fun j => f (Choices.arrow i j))).reverse) z

theorem arm_length_le_nodes (f : ArmArrow ι n → Choices.Rule) (z : ℤ) (i : ι) :
    (arm f z i).length ≤ armNodes f z i := by
  rw [arm,assignments,List.length_map]
  exact paths_le_nodes _ z []

theorem Sparse.armNodes_le (f : ArmArrow ι n → Choices.Rule) (i : ι)
    (p : Arm n) (foot : p 0 = 0)
    (ok : ∀ j, Step (f (Choices.arrow i j)) (p j) (Choices.next p v j)) (hz : 0 ≤ z) :
    armNodes f z i ≤ (n+2) * (z.toNat+v.toNat).choose v.toNat := by
  have h := (Chain.ofFn (fun j => f (Choices.arrow i j)) p foot ok).forward.nodes_le hz
  rw [forward_length,List.length_reverse,List.length_ofFn] at h
  exact h

theorem Bands.armNodes_le (f : ArmArrow ι n → Choices.Rule) (i : ι)
    (p : Arm n) (foot : p 0 = 0)
    (ok : ∀ j, Step (f (Choices.arrow i j)) (p j) (Choices.next p v j))
    (hz : 0 ≤ z ∧ z ≤ v) :
    armNodes f z i ≤ (n+2) * v.toNat.choose z.toNat := by
  have h := (Chain.ofFn (fun j => f (Choices.arrow i j)) p foot ok).forward.nodes_le hz
  rw [forward_length,List.length_reverse,List.length_ofFn] at h
  exact h

theorem meet_nodes_le (inc : Inside.Increasing r) (i : ι) (foot : r (some (i,0)) = 0)
    (hz : 0 ≤ z ∧ z ≤ r none) :
    armNodes (meetRule r) z i ≤ (n+2) * (r none).toNat.choose z.toNat := by
  have step (b : ArmArrow ι n) :
      Bands.Step (meetRule r b) (r (armSource b)) (r (armTarget b)) :=
    ⟨le_max_left _ _,le_rfl,inc b,le_rfl⟩
  refine Bands.armNodes_le _ i (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact step (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact step (i,some j)

theorem lower_nodes_le (inc : Inside.Increasing r) (i : ι) (foot : r (some (i,0)) = 0)
    (flat : FlatDown r c) (hz : 0 ≤ z) :
    armNodes (lowerRule r c) z i ≤
      (n+2) * (z.toNat + (r none).toNat).choose (r none).toNat := by
  refine Sparse.armNodes_le _ i (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact lower_step inc flat (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact lower_step inc flat (i,some j)

theorem upper_nodes_le (inc : Inside.Increasing r) (nn : 0 ≤ r)
    (i : ι) (foot : r (some (i,0)) = 0) (flat : FlatUp r w) (hz : 0 ≤ z) :
    armNodes (upperRule r w) z i ≤
      (n+2) * (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1) := by
  rw [show (r none).toNat + 1 = (r none + 1).toNat by have : 0 ≤ r none := nn none; omega]
  refine Sparse.armNodes_le _ i (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact upper_step inc nn flat (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact upper_step inc nn flat (i,some j)

variable [Fintype ι] {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

theorem Ordinary.meet_nodes (o : Ordinary r) (i : ι) (h : z ∈ trials r) :
    armNodes (meetRule r) z i ≤ (n+2) * (r none).toNat.choose z.toNat :=
  meet_nodes_le o.left i (o.foot i)
    ⟨(meet_center (trial_center h)).1,(trial_center h).2⟩

theorem Ordinary.down_nodes (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (i : ι) (hz : 0 ≤ z) :
    armNodes (lowerRule r (dims ι n - rk (X.val ⊔ Y.val))) z i ≤
      (n+2) * (z.toNat + (r none).toNat).choose (r none).toNat :=
  lower_nodes_le o.left i (o.foot i) (exterior_flat q X Y) hz

theorem Ordinary.up_nodes [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U)
    (i : ι) (hz : 0 ≤ z) :
    armNodes (upperRule r (rk (X.val ⊓ Y.val) + rk U)) z i ≤
      (n+2) * (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1) :=
  upper_nodes_le o.left o.nonneg i (o.foot i) (window_flat q X Y u) hz

theorem Ordinary.meet_nodes_sum (o : Ordinary r) (i : ι) :
    (∑ z ∈ trials r, armNodes (meetRule r) z i) ≤ (n+2) * 2^(r none).toNat := by
  apply (Finset.sum_le_sum fun _ => o.meet_nodes i).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (trial_sum r)

theorem Ordinary.down_nodes_sum (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (i : ι) :
    (∑ z ∈ downTrials r, armNodes (lowerRule r (dims ι n - rk (X.val ⊔ Y.val))) z i) ≤
      (n+2) * ((r none).toNat + (r none).toNat + 1).choose ((r none).toNat+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.down_nodes q X Y i (down_bounds hz).1).trans
  rw [← Finset.mul_sum,← Nat.sum_range_add_choose]
  exact Nat.mul_le_mul_left _
    (down_sum r (fun x => (x + (r none).toNat).choose (r none).toNat))

theorem Ordinary.up_nodes_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ upTrials r, armNodes (upperRule r (rk (X.val ⊓ Y.val) + rk U)) z i) ≤
      (n+2) * (n + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_nodes q X Y u i
    ((o.nonneg none).trans (up_bounds hz).1)).trans
  rw [← Finset.mul_sum,← Nat.sum_range_add_choose]
  apply Nat.mul_le_mul_left
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (up_bounds h).1,
    by have := up_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

theorem Ordinary.cap_nodes_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ capTrials r, armNodes (upperRule r (rk (X.val ⊓ Y.val) + rk U)) z i) ≤
      (n+2) * (2*(r none).toNat + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_nodes q X Y u i
    ((o.nonneg none).trans (cap_bounds hz).1.1)).trans
  rw [← Finset.mul_sum,← Nat.sum_range_add_choose]
  apply Nat.mul_le_mul_left
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (cap_bounds h).1.1,
    by have := cap_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

end ThreePlane.Compute.LR.DP
