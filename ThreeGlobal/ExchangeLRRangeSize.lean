module

public import ThreeGlobal.ExchangeLRZeta
public import ThreeGlobal.ExchangeLRBoxQuery
public import ThreeGlobal.ExchangeLRCreateSize

/-!
# Magnitudes throughout cumulative sums and box queries

Each entry written during a pass is already its final value for that pass.
The sum ranges over a subset of the original nonnegative input. The same
total therefore bounds every intermediate table and every query subtree.
For data supported on a single area, only the width of that layer enters.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

open Magnitude

variable {k m a A : ℕ}

theorem partialSum_le (f : Part k m → ℕ) (r : ℕ) (z : Part k m) :
    partialSum f r z ≤ ∑ x, f x := by
  unfold partialSum
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact Nat.zero_le _

/-- The input may vanish on any subset of the chosen layer. -/
theorem sum_le_width {f : Part k m → ℕ} (off : ∀ x, size x ≠ a → f x = 0)
    (on : ∀ x, size x = a → f x ≤ A) :
    (∑ x, f x) ≤ A * (k+m+1)^(k-1) := by
  calc
    _ ≤ ∑ _x ∈ layer (states k m) a, A := by
      rw [layer, states_eq, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split
      next h => exact on x h
      next h => exact (off x h).le
    _ = A * (bucket (group (parts k m)) a).length := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, bucket_group]
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (bucket_le (index k m) a)

theorem partialSum_le_width {f : Part k m → ℕ} (off : ∀ x, size x ≠ a → f x = 0)
    (on : ∀ x, size x = a → f x ≤ A) (r : ℕ) (z : Part k m) :
    partialSum f r z ≤ A * (k+m+1)^(k-1) :=
  (partialSum_le f r z).trans (sum_le_width off on)

private theorem untouched (v : Vector) (i : Fin k) {z : Part k m}
    {xs : List (Part k m)} (absent : z ∉ xs) (out : Vector) :
    atPart (xs.foldl (insert v i) out) z = atPart out z := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ z := fun e => absent (List.mem_cons.mpr (.inl e.symm))
    rw [List.foldl_cons, ih (fun h => absent (List.mem_cons_of_mem _ h)), insert]
    dsimp only
    rw [atPart, Std.HashMap.getD_insert,
      ite_eq_right (fun e => ne (key_injective (beq_iff_eq.mp e)))]
    rfl

/-- A key already written cannot occur again in the rest of this pass. -/
theorem pass_prefix_eq (I : Index k m) (base : Vector) (i : Fin k)
    {xs ys : List (Part k m)} (cut : xs ++ ys = sorted I) (z : Part k m) :
    atPart (xs.foldl (insert (passes (sorted I) base i.val i.isLt.le) i) ∅) z =
      if z ∈ xs then partialSum (atPart base) (i.val+1) z else 0 := by
  by_cases seen : z ∈ xs
  · rw [ite_eq_left seen]
    have nd : (xs ++ ys).Nodup := by
      rw [cut]
      exact sorted_nodup I
    have absent : z ∉ ys := fun h => (List.nodup_append.mp nd).2.2 z seen z h rfl
    rw [← untouched _ i absent, ← List.foldl_append, cut]
    have h := passes_eq I base (i.val+1) i.isLt z
    rw [passes] at h
    exact h
  rw [ite_eq_right seen, untouched _ i seen]
  simp [atPart]

theorem passes_le (I : Index k m) (base : Vector) (r : ℕ) (h : r ≤ k) (z : Part k m) :
    atPart (passes (sorted I) base r h) z ≤ ∑ x : Part k m, atPart base x :=
  (passes_eq I base r h z).trans_le (partialSum_le _ _ _)

theorem zeta_le (I : Index k m) (base : Vector) (z : Part k m) :
    atPart (zeta I base) z ≤ ∑ x : Part k m, atPart base x :=
  passes_le I base k le_rfl z

/-- The mass bound is attained at the full rectangle. -/
theorem zeta_rectangle (I : Index k m) (base : Vector) :
    atPart (zeta I base) (rectangle k m) = ∑ x : Part k m, atPart base x := by
  rw [zeta_eq]
  exact Finset.sum_congr rfl fun x _ => ite_eq_left (fun i => bound x i)

/-- This applies to either operand of any recursive subtraction, for
any remaining list and any clipped upper bound. -/
theorem differences_le {read : Part k m → ℕ} (h : ∀ u, read u ≤ A)
    (z : Part k m) (rows : List (Fin k)) (t : Part k m) :
    differences read Nat.sub z rows t ≤ A := by
  induction rows generalizing t with
  | nil => exact h t
  | cons i rows ih =>
    rw [differences]
    exact (Nat.sub_le _ _).trans (ih t)

/-- With the positive lower bounds used by the query, every subtraction
is exact. Both operands fit under the original mass bound. -/
theorem differences_operands (I : Index k m) (base : Vector) (z t : Part k m)
    (i : Fin k) (rows : List (Fin k)) (pos : ∀ j ∈ i :: rows, 0 < lowerAt z j.val) :
    let d := differences (atPart (zeta I base)) Nat.sub z rows
    d (clipUpper t i (lowerAt z i.val - 1)) ≤ d t ∧
      d t ≤ ∑ x : Part k m, atPart base x := by
  have p : ∀ j ∈ rows, 0 < lowerAt z j.val := fun j hj => pos j (List.mem_cons_of_mem _ hj)
  dsimp only
  refine ⟨?_, differences_le (zeta_le I base) z rows t⟩
  rw [differences_eq _ _ (zeta_eq I base) z rows _ p,
    differences_eq _ _ (zeta_eq I base) z rows t p,
    split_box (atPart base) z t rows i (pos i (List.mem_cons_self ..))]
  exact Nat.le_add_left _ _

/-- Cover completed passes, every intermediate table, and all recursive
query results, including reads at the leaves. -/
structure Values (I : Index k m) (base : Vector) (P : ℕ → Prop) : Prop where
  afterPass : ∀ (r : ℕ) (h : r ≤ k) (z : Part k m),
    P (atPart (passes (sorted I) base r h) z)
  duringPass : ∀ (i : Fin k) {xs ys : List (Part k m)}, xs ++ ys = sorted I →
    ∀ z : Part k m, P (atPart (xs.foldl (insert (passes (sorted I) base i.val i.isLt.le) i) ∅) z)
  node : ∀ (z : Part k m) (rows : List (Fin k)) (t : Part k m),
    P (differences (atPart (zeta I base)) Nat.sub z rows t)

variable {I : Index k m} {base : Vector} {P Q : ℕ → Prop}

theorem Values.mono (h : Values I base P) (imp : ∀ u, P u → Q u) : Values I base Q where
  afterPass r hr z := imp _ (h.afterPass r hr z)
  duringPass i _ _ cut z := imp _ (h.duringPass i cut z)
  node z rows t := imp _ (h.node z rows t)

/-- The sum computed by `insert` is exactly the entry just written. -/
theorem Values.addition (h : Values I base P) (i : Fin k)
    {xs ys : List (Part k m)} {z : Part k m} (cut : xs ++ z :: ys = sorted I) :
    let v := passes (sorted I) base i.val i.isLt.le
    let out := xs.foldl (insert v i) ∅
    P (atPart v z + match prev i z with
      | none => 0
      | some y => atPart out y) := by
  have e : (xs ++ [z]) ++ ys = sorted I := by simpa using cut
  have step := h.duringPass i e z
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, insert] at step
  dsimp only at step
  rw [atPart, Std.HashMap.getD_insert_self] at step
  exact step

theorem Values.result (h : Values I base P) (z : Part k m) : P (query (zeta I base) z) :=
  h.node z (queryRows z) z

theorem values_le (I : Index k m) (base : Vector) :
    Values I base (fun u => u ≤ ∑ x : Part k m, atPart base x) where
  afterPass := passes_le I base
  duringPass i _ _ cut z := by
    rw [pass_prefix_eq I base i cut]
    split
    · exact partialSum_le _ _ _
    exact Nat.zero_le _
  node := differences_le (zeta_le I base)

theorem values_le_width (I : Index k m) (base : Vector)
    (off : ∀ x : Part k m, size x ≠ a → atPart base x = 0)
    (on : ∀ x : Part k m, size x = a → atPart base x ≤ A) :
    Values I base (fun u => u ≤ A * (k+m+1)^(k-1)) :=
  (values_le I base).mono fun _ h => h.trans (sum_le_width off on)

/-- The table input used by the batched strip operator. Only the
coefficients on the indicated area need to satisfy the bound. -/
theorem memo_values_le (I : Index k m) (a : ℕ) (f : Part k m → ℕ)
    (on : ∀ x, size x = a → f x ≤ A) :
    Values I (memo (bucket I.layers a) f) (fun u => u ≤ A * (k+m+1)^(k-1)) := by
  apply values_le_width (a := a)
  · intro x hx
    rw [memo_at, ite_eq_right (mt (mem_bucket I a x).mp hx)]
  intro x hx
  rw [memo_at, ite_eq_left ((mem_bucket I a x).mpr hx)]
  exact on x hx

theorem memo_values_bits (I : Index k m) (a : ℕ) (f : Part k m → ℕ) {r : ℕ}
    (on : ∀ x, size x = a → f x ≤ width k m ^ r) :
    Values I (memo (bucket I.layers a) f) (fun u => bitLength u ≤ bits k m (r+1)) := by
  refine (memo_values_le I a f on).mono fun u hu => bits_le ?_
  rw [pow_succ]
  exact hu

theorem base_values_bits (I : Index k m) {s : State} {l : List (Part k m)} (ok : Correct s l) :
    Values I (memo (bucket I.layers s.degree) (atPart s.data))
      (fun u => bitLength u ≤ bits k m (max 1 k * (l.length-1) + 1)) := by
  apply memo_values_bits
  intro z _
  rw [pow_mul, ok.2, ← Product.coefficient_eq (Slice.factor k m)]
  exact Magnitude.coefficient_le l z

theorem child_values_bits (I : Index k m) {s : State} {l : List (Part k m)} (ok : Correct s l)
    {n : ℕ} {y : Part k m} (sh : Create.Short n y) :
    Values I (memo (bucket I.layers (s.degree + size y)) (atPart (Create.create I s n y)))
      (fun u => bitLength u ≤ bits k m (max 1 k * l.length + 1)) := by
  apply memo_values_bits
  intro z _
  rw [pow_mul]
  exact Create.create_le I ok sh z

end ThreePlane.Compute.LR.Product.Range
