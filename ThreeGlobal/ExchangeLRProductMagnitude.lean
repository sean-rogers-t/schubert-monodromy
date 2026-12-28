module

public import ThreeGlobal.ExchangeLRProductBudget
public import Mathlib.Data.Nat.Log

/-!
# Binary sizes throughout indexed Littlewood–Richardson multiplication

An input vector bounded by A gives a table row bound of A W^j for
each partition supported in its first j rows, j positive. Here W
bounds the length of an area bucket. The positive sum after a cut
uses a row with strictly fewer occupied positions. Subtracting the
correction cannot increase the result. This works for every prefix
of every schedule, including a schedule after pruning.

The last estimates use the number of factors and the logarithm of the
ambient dimension. They concern integer sizes, independently of the
time required to generate the table.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Magnitude

variable {k m A : ℕ}

/-- Common bound for the number of partitions of one fixed area. -/
def width (k m : ℕ) := (k+m+1)^(k-1)

theorem width_pos (k m : ℕ) : 0 < width k m := by
  unfold width
  positivity

theorem bucket_le (I : Index k m) (b : ℕ) : (bucket I.layers b).length ≤ width k m := by
  rw [index_unique I]
  cases k with
  | zero => simpa [index,width] using bucket_length 0 m b
  | succ k =>
    apply (bucket_length_succ k m b).trans
    rw [width,Nat.succ_sub_one]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)

/-- All readable entries of the current product vector. -/
def VectorBound (k m : ℕ) (v : State) (A : ℕ) : Prop :=
  ∀ z : Part k m, atPart v.data z ≤ A

/-- The exponent is a positive upper bound on the number of rows
of the row label. The empty label may use exponent one. -/
def TableBound (k m : ℕ) (T : Table) (A : ℕ) : Prop :=
  ∀ x z : Part k m, ∀ j : ℕ, 0 < j → (∀ i : Fin k, j ≤ i.val → get x i = 0) →
    entry T x z ≤ A * width k m ^ j

private theorem full (x : Part k m) (i : Fin k) (hi : max 1 k ≤ i.val) : get x i = 0 := by
  omega

theorem TableBound.uniform {T : Table} (h : TableBound k m T A) (x z : Part k m) :
    entry T x z ≤ A * width k m ^ max 1 k :=
  h x z _ (by omega) (full x)

theorem empty_bound (k m A : ℕ) : TableBound k m ∅ A := by
  intro x z j _ _
  simp [entry,atRow,atPart]

private theorem mapped_sum {α : Type} (xs : List α) (f : α → ℕ) {B : ℕ}
    (h : ∀ x, f x ≤ B) : (xs.map f).sum ≤ B * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ B]
    exact Nat.add_le_add (h x) ih

private theorem sublist_sum {xs ys : List ℕ} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    rw [List.sum_cons]
    exact ih.trans (Nat.le_add_left ..)
  | cons_cons x _ ih =>
    rw [List.sum_cons,List.sum_cons]
    exact Nat.add_le_add le_rfl ih

/-- The actual list summed in liftRow, including failed interlacing tests. -/
def rowTerms (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m) :=
  xs.map fun x => if across x z then f x else 0

private theorem rowTerms_le (I : Index k m) (b : ℕ) (f : Part k m → ℕ) (z : Part k m)
    {B : ℕ} (h : ∀ x, f x ≤ B) :
    (rowTerms (bucket I.layers b) f z).sum ≤ B * width k m := by
  apply le_trans _ (Nat.mul_le_mul_left B (bucket_le I b))
  apply mapped_sum
  intro x
  split
  · exact h x
  exact Nat.zero_le _

/-- The positive terms of prepare for one output. -/
def sourceTerms (I : Index k m) (v : State) (T : Table) (x z : Part k m) : List ℕ :=
  if h : Row x then
    rowTerms (bucket I.layers v.degree) (atPart v.data) z
  else
    let p := cut x (last x h)
    rowTerms (bucket I.layers (size p + v.degree)) (entry T p) z

/-- The subtracted terms of prepare for one output. -/
def correctionTerms (I : Index k m) (T : Table) (x z : Part k m) : List ℕ :=
  if h : Row x then []
  else
    let other := (bucket I.layers (size x)).filter fun w => alternatives x h w
    other.map fun w => entry T w z

theorem prepare_eq_terms (I : Index k m) (v : State) (T : Table) (x z : Part k m) :
    prepare I.layers v.degree (atPart v.data) (entry T) x z =
      (sourceTerms I v T x z).sum - (correctionTerms I T x z).sum := by
  rw [prepare,sourceTerms,correctionTerms]
  split <;> rfl

variable {v : State} {T : Table}

theorem source_le (I : Index k m) (base : VectorBound k m v A) (tab : TableBound k m T A)
    (x z : Part k m) (j : ℕ) (pos : 0 < j) (tail : ∀ i : Fin k, j ≤ i.val → get x i = 0) :
    (sourceTerms I v T x z).sum ≤ A * width k m ^ j := by
  rw [sourceTerms]
  split
  · apply (rowTerms_le I v.degree (atPart v.data) z base).trans
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  next h =>
    have hr : 0 < (last x h).val := by
      by_contra! bad
      apply h
      intro i hi
      exact after_last h i (by omega)
    have small : (last x h).val < j := by
      by_contra! bad
      exact (last_pos h).ne' (tail _ bad)
    have lower (u : Part k m) :
        entry T (cut x (last x h)) u ≤ A * width k m ^ (last x h).val := by
      apply tab _ _ _ hr
      intro i hi
      rw [get_cut,ite_eq_right (by omega)]
    apply (rowTerms_le I _ _ z lower).trans
    rw [Nat.mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos ..) small)

theorem correction_le (I : Index k m) (tab : TableBound k m T A) (x z : Part k m) :
    (correctionTerms I T x z).sum ≤ (A * width k m ^ max 1 k) * width k m := by
  rw [correctionTerms]
  split
  · exact Nat.zero_le _
  next h =>
    let other := (bucket I.layers (size x)).filter fun w => alternatives x h w
    apply (mapped_sum other (fun w => entry T w z) (fun w => tab.uniform w z)).trans
    exact Nat.mul_le_mul_left _ ((List.length_filter_le ..).trans (bucket_le I _))

theorem prepare_le (I : Index k m) (base : VectorBound k m v A) (tab : TableBound k m T A)
    (x z : Part k m) (j : ℕ) (pos : 0 < j) (tail : ∀ i : Fin k, j ≤ i.val → get x i = 0) :
    prepare I.layers v.degree (atPart v.data) (entry T) x z ≤ A * width k m ^ j := by
  rw [prepare_eq_terms]
  exact (Nat.sub_le ..).trans (source_le I base tab x z j pos tail)

/-- Each insertion preserves the row-sensitive bound, even if the row
was already present or the schedule is incomplete. -/
theorem fill_bound (I : Index k m) (base : VectorBound k m v A) (tab : TableBound k m T A)
    (x : Part k m) : TableBound k m (fill I.layers v T x) A := by
  intro y z j pos tail
  by_cases e : x = y
  · subst y
    rw [entry,atRow,fill]
    dsimp only
    rw [Std.HashMap.getD_insert_self,memo_at]
    split
    · exact prepare_le I base tab x z j pos tail
    exact Nat.zero_le _
  have same : atRow (fill I.layers v T x) y = atRow T y := by
    simp only [atRow,fill,Std.HashMap.getD_insert,beq_iff_eq,ite_eq_right (key_injective.ne e)]
  rw [entry,same]
  exact tab y z j pos tail

/-- Every intermediate table, for any number of rows already filled. -/
theorem table_bound (I : Index k m) (base : VectorBound k m v A)
    (xs : List (Part k m)) : TableBound k m (xs.foldl (fill I.layers v) ∅) A := by
  suffices step : ∀ U, TableBound k m U A → TableBound k m (xs.foldl (fill I.layers v) U) A from
    step ∅ (empty_bound k m A)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro U h
    rw [List.foldl_cons]
    exact ih _ (fill_bound I base h x)

/-- One actual indexed multiplication, with either a single row or
the pruned schedule. -/
theorem indexed_bound (I : Index k m) (base : VectorBound k m v A) (x : Part k m) :
    VectorBound k m (indexed I.items I.layers v x) (A * width k m ^ max 1 k) := by
  intro z
  simp only [indexed]
  split
  next h =>
    rw [memo_at]
    split
    · rw [prepare,dite_eq_left h]
      apply (rowTerms_le I _ (atPart v.data) z base).trans
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    exact Nat.zero_le _
  exact (table_bound I base (relevant I.layers x (schedule I.items x))).uniform x z

/-- The bound after t multiplications from a single seed. -/
def scale (k m t : ℕ) := (width k m ^ max 1 k) ^ t
theorem seed_bound (x : Part k m) : VectorBound k m (seed x) 1 := by
  intro z
  rw [seed_at]
  split <;> omega

private theorem iterated (I : Index k m) (base : VectorBound k m v A)
    (xs : List (Part k m)) :
    VectorBound k m (xs.foldl (indexed I.items I.layers) v) (A * scale k m xs.length) := by
  induction xs generalizing v A with
  | nil => simpa only [List.foldl_nil,List.length_nil,scale,pow_zero,Nat.mul_one] using base
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons]
    simpa only [scale,pow_succ',Nat.mul_assoc] using ih (indexed_bound I base x)

/-- Bound at any prefix of the multiplications, in the supplied order. -/
theorem vector_bound (I : Index k m) (x : Part k m) (xs : List (Part k m)) :
    VectorBound k m (xs.foldl (indexed I.items I.layers) (seed x)) (scale k m xs.length) := by
  simpa only [Nat.one_mul] using iterated I (seed_bound x) xs

theorem accumulate_bound (xs : List (Part k m)) :
    VectorBound k m (accumulate xs) (scale k m (xs.length-1)) := by
  match xs with
  | [] => simpa only [scale,List.length_nil,Nat.zero_sub,pow_zero,accumulate] using
      seed_bound (emptyPart k m)
  | [x] => simpa only [scale,List.length_cons,List.length_nil,Nat.succ_sub_one,pow_zero,accumulate]
      using seed_bound x
  | x :: y :: ys => exact vector_bound (index k m) x (y :: ys)

theorem coefficient_le (xs : List (Part k m)) (z : Part k m) :
    coefficient xs z ≤ scale k m (xs.length-1) := by
  rw [← (arrange_perm xs).length_eq]
  exact accumulate_bound (arrange xs) z

/-- Holding out one factor at top degree saves one more multiplication. -/
theorem degree_le (xs : List (Part k m)) : degree xs ≤ scale k m (xs.length-2) := by
  have len := (arrange_perm xs).length_eq
  rw [degree]
  split
  next h =>
    rw [h] at len
    rw [← len]
    exact coefficient_le [] _
  next x ys h =>
    rw [h] at len
    rw [← len,List.length_cons]
    rw [show ys.length + 1 - 2 = ys.length - 1 by omega]
    exact accumulate_bound ys _

/-- Binary length, with zero represented by the empty string. -/
def bitLength (u : ℕ) := Nat.clog 2 (u+1)

/-- Number of bits sufficient for an integer bounded by width^r. -/
def bits (k m r : ℕ) := Nat.clog 2 (k+m+1) * (k-1) * r + 1

theorem bits_le {u r : ℕ} (h : u ≤ width k m ^ r) : bitLength u ≤ bits k m r := by
  have b := Nat.le_pow_clog (b := 2) (by decide) (k+m+1)
  have e := h.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left b (k-1)) r)
  rw [← pow_mul,← pow_mul,← Nat.mul_assoc] at e
  rw [bitLength,bits,Nat.clog_le_iff_le_pow (by decide)]
  exact Nat.lt_of_le_of_lt e (Nat.pow_lt_pow_succ (a := 2) (by decide))

theorem coefficient_bits (xs : List (Part k m)) (z : Part k m) :
    bitLength (coefficient xs z) ≤ bits k m (max 1 k * (xs.length-1)) := by
  apply bits_le
  rw [pow_mul]
  exact coefficient_le xs z

theorem degree_bits (xs : List (Part k m)) :
    bitLength (degree xs) ≤ bits k m (max 1 k * (xs.length-2)) := by
  apply bits_le
  rw [pow_mul]
  exact degree_le xs

/-- Binary lengths inside a multiplication. After xs have been
multiplied into the seed, take any prefix of the new table and
any sublist of the source or correction terms at an output. In
particular this covers intermediate partial sums in either order,
and xs = [] gives the binary support calculation. -/
theorem partial_sum_bits (I : Index k m) (seedLabel : Part k m) (xs rows : List (Part k m))
    (x z : Part k m) :
    let u := xs.foldl (indexed I.items I.layers) (seed seedLabel)
    let U := rows.foldl (fill I.layers u) ∅
    ∀ l : List ℕ, l.Sublist (sourceTerms I u U x z) ∨ l.Sublist (correctionTerms I U x z) →
      bitLength l.sum ≤ bits k m (max 1 k * (xs.length+1) + 1) := by
  dsimp only
  intro l hl
  have base := vector_bound I seedLabel xs
  have tab := table_bound I base rows
  apply bits_le
  rw [pow_succ,pow_mul,pow_succ]
  rcases hl with h | h
  · apply (sublist_sum h).trans
    apply (source_le I base tab x z (max 1 k) (by omega) (full x)).trans
    exact Nat.le_mul_of_pos_right _ (width_pos k m)
  exact (sublist_sum h).trans (correction_le I tab x z)

end ThreePlane.Compute.LR.Product.Magnitude
