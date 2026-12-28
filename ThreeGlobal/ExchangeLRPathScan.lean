module

public import ThreeGlobal.ExchangeLRPath

/-!
# Linear work per row of the fusion table

For fixed strip size `a`, successive entries of the same parity sum
over intervals with endpoints `|r-a|` and `r+a` in steps of two.
Passing from `r` to `r+2` introduces one new high term. At the low
end it adds a term, changes nothing, or removes a term. The resulting
calculation uses at most four array reads per output entry.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

def window (f : ℕ → ℕ) (a r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min r a + 1), f (r + a - 2*i)

theorem window_zero (f : ℕ → ℕ) (a : ℕ) : window f a 0 = f a := by
  simp [window]

theorem window_one (f : ℕ → ℕ) (a : ℕ) :
    window f a 1 = f (a+1) + (if a = 0 then 0 else f (a-1)) := by
  cases a with
  | zero => simp [window]
  | succ a =>
    rw [window, min_eq_left (by omega), Finset.sum_range_succ]
    simp [Nat.add_comm 1]

theorem window_step (f : ℕ → ℕ) (a r : ℕ) :
    window f a (r+2) = window f a r + f (r+2+a) +
      (if r+2 ≤ a then f (a-r-2) else 0) - (if a ≤ r then f (r-a) else 0) := by
  have shift (k : ℕ) :
      ∑ i ∈ Finset.range k, f (r+2+a-2*(i+1)) =
        ∑ i ∈ Finset.range k, f (r+a-2*i) := by
    exact Finset.sum_congr rfl fun i _ => congrArg f (by omega)
  rw [window, window, Finset.sum_range_succ', shift, Nat.mul_zero, Nat.sub_zero]
  by_cases h : a ≤ r
  · rw [min_eq_right (by omega : a ≤ r+2), min_eq_right h, Finset.sum_range_succ,
      ite_eq_right (by omega : ¬ r+2 ≤ a), ite_eq_left h, show r+a-2*a = r-a by omega]
    omega
  by_cases k : r+2 ≤ a
  · rw [min_eq_left k, min_eq_left (by omega : r ≤ a), Finset.sum_range_succ,
      ite_eq_left k, ite_eq_right h, show r+a-2*(r+1) = a-r-2 by omega]
    omega
  rw [min_eq_right (by omega : a ≤ r+2), min_eq_left (by omega : r ≤ a),
    ite_eq_right k, ite_eq_right h, show a = r+1 by omega]
  omega

def read (x : Array ℕ) (i : ℕ) := (x[i]?).getD 0

/-- `x` is the old row. `y` is the prefix already computed in this row. -/
def entry (x : Array ℕ) (a : ℕ) (y : Array ℕ) : ℕ → ℕ
  | 0 => read x a
  | 1 => read x (a+1) + (if a = 0 then 0 else read x (a-1))
  | r+2 => read y r + read x (r+2+a) +
      (if r+2 ≤ a then read x (a-r-2) else 0) - (if a ≤ r then read x (r-a) else 0)

def scan (x : Array ℕ) (a n : ℕ) : Array ℕ :=
  Nat.foldTR n (fun r _ y => y.push (entry x a y r)) #[]

theorem scan_succ (x : Array ℕ) (a n : ℕ) :
    scan x a (n+1) = (scan x a n).push (entry x a (scan x a n) n) := by
  simp only [scan, ← Nat.fold_eq_foldTR, Nat.fold_succ]

@[simp] theorem size_scan (x : Array ℕ) (a n : ℕ) : (scan x a n).size = n := by
  induction n with
  | zero => simp [scan, ← Nat.fold_eq_foldTR]
  | succ n ih => rw [scan_succ, Array.size_push, ih]

theorem read_scan (x : Array ℕ) (a n : ℕ) {i : ℕ} (hi : i < n) :
    read (scan x a n) i = window (read x) a i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [scan_succ, read, Array.getElem?_push, size_scan]
    split
    next e =>
      subst i
      rw [Option.getD_some]
      match n with
      | 0 => rw [entry, window_zero]
      | 1 => rw [entry, window_one]
      | r+2 => rw [entry, ih (by omega : r < r+2), window_step]
    exact ih (by omega)

/-- Fold from the suffix without retaining a stack of partially computed rows. -/
def fastTable (t : List ℕ) : Array ℕ :=
  t.reverse.foldl (fun x a => scan x a (x.size + a)) #[1]

def fastCount (t : List ℕ) : ℕ := read (fastTable t) 0

theorem fastTable_eq (t : List ℕ) : fastTable t = table t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have h : fastTable (a :: t) = scan (fastTable t) a ((fastTable t).size + a) := by
      simp [fastTable]
    rw [h, ih, table]
    apply Array.ext
    · simp
    intro i hi hj
    have u := read_scan (table t) a ((table t).size + a) (i := i) (by simpa using hi)
    rw [read, Array.getElem?_eq_getElem hi, Option.getD_some] at u
    rw [Array.getElem_ofFn]
    exact u

theorem fastCount_eq (t : List ℕ) : fastCount t = count t := by
  rw [fastCount, fastTable_eq]
  rfl

end ThreePlane.Compute.LR
