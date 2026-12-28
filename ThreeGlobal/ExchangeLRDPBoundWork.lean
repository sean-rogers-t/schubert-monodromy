module

public import ThreeGlobal.ExchangeLRDPBoundBase

/-!
# Work before compression

The raw list at one step is a sum of products of support lengths.
Every binary support is duplicate-free and concentrated in one area.
Thus the largest area classes give a uniform bound per ticket and
retained state. The total bound counts candidates entering compression,
excluding the work of computing individual LR products and hash keys.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open Product

variable {ι : Type} {n k m s t : ℕ}

/-- Size of the largest area class. -/
def breadth (k m : ℕ) : ℕ :=
  let B := group (parts k m)
  (Finset.range (k*m+1)).sup fun b => (bucket B b).length

theorem breadth_le (k m : ℕ) : breadth k m ≤ (k+m).choose k :=
  Finset.sup_le fun b _ => bucket_length k m b

theorem support_length_le (x y : Part k m) :
    (transition x y).length ≤ (bucket (index k m).layers (size x + size y)).length := by
  apply (nodup_transition x y).length_le_of_subset
  exact fun z hz => (mem_bucket ..).mpr (binary_area ((mem_transition ..).mp hz))

theorem transition_le (x y : Part k m) : (transition x y).length ≤ breadth k m := by
  by_cases ok : size x + size y ≤ k*m
  · exact (support_length_le x y).trans
      (Finset.le_sup (f := fun b => (bucket (index k m).layers b).length)
        (s := Finset.range (k*m+1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le ok)))
  have empty : transition x y = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
    have := binary_area ((mem_transition ..).mp hz)
    have := size_dual_add z
    omega
  rw [empty]
  exact Nat.zero_le _

variable [DecidableEq ι]

theorem advance_length (f : Trans k m) (g : Trans s t)
    (i : ι) (a : Ticket n k m s t) (S : State ι n k m s t) :
    (advance f g i a S).length =
      (f S.left a.left).length * (g S.right a.right).length := by
  simp [advance,List.length_flatMap,List.sum_replicate]

theorem advance_le (i : ι) (a : Ticket n k m s t) (S : State ι n k m s t) :
    (advance transition transition i a S).length ≤ breadth k m * breadth s t := by
  rw [advance_length]
  exact Nat.mul_le_mul (transition_le ..) (transition_le ..)

/-- The actual list passed to compression at the next arm. -/
def unpruned (menu : Menu ι n k m s t) (i : ι) (xs : List (State ι n k m s t)) :=
  (menu i).flatMap fun a => xs.flatMap (advance transition transition i a)

theorem extend_eq_compact (menu : Menu ι n k m s t) (i : ι)
    (xs : List (State ι n k m s t)) :
    extend transition transition menu i xs =
      compact State.code State.value (unpruned menu i xs) := rfl

theorem unpruned_length (menu : Menu ι n k m s t) (i : ι)
    (xs : List (State ι n k m s t)) :
    (unpruned menu i xs).length =
      ((menu i).map fun a => (xs.map fun S =>
        (transition S.left a.left).length * (transition S.right a.right).length).sum).sum := by
  simp only [unpruned,List.length_flatMap,advance_length]

private theorem flat_length {A B : Type} {f : A → List B} {d : ℕ} (h : ∀ a, (f a).length ≤ d)
    (xs : List A) : (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ d]
    exact Nat.add_le_add (h a) ih

theorem unpruned_le (menu : Menu ι n k m s t) (i : ι)
    (xs : List (State ι n k m s t)) :
    (unpruned menu i xs).length ≤
      (menu i).length * (xs.length * (breadth k m * breadth s t)) :=
  flat_length (fun a => flat_length (advance_le i a) xs) (menu i)

/-- Candidate count for the next arm after a given prefix. -/
theorem next_le (menu : Menu ι n k m s t) (i : ι) (l : List ι) :
    (unpruned menu i (compute transition transition menu l)).length ≤
      (menu i).length * (((2 * radius menu l + 1) * (k+m).choose k * (s+t).choose s) *
        (breadth k m * breadth s t)) :=
  (unpruned_le ..).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (compute_le ..)))

/-- Count every entry generated before compression, including collisions. -/
def candidates (menu : Menu ι n k m s t) : List ι → ℕ
  | [] => 0
  | i :: l => (unpruned menu i (compute transition transition menu l)).length +
      candidates menu l

theorem candidates_le (menu : Menu ι n k m s t) (l : List ι) :
    candidates menu l ≤ (l.map fun i => (menu i).length).sum *
      (((2 * radius menu l + 1) * (k+m).choose k * (s+t).choose s) *
        (breadth k m * breadth s t)) := by
  induction l with
  | nil => simp [candidates]
  | cons i l ih =>
    rw [candidates,List.map_cons,List.sum_cons,Nat.add_mul]
    have e : radius menu l ≤ radius menu (i :: l) := Nat.le_add_left ..
    apply (Nat.add_le_add (next_le menu i l) ih).trans
    gcongr

theorem candidates_choose_le (menu : Menu ι n k m s t) (l : List ι) :
    candidates menu l ≤ (l.map fun i => (menu i).length).sum * (2 * radius menu l + 1) *
      ((k+m).choose k * (s+t).choose s) ^ 2 := by
  apply (candidates_le menu l).trans
  rw [pow_two]
  simp only [Nat.mul_assoc]
  have := breadth_le k m
  have := breadth_le s t
  gcongr

end ThreePlane.Compute.LR.DP
