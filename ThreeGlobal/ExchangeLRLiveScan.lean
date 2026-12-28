module

public import ThreeGlobal.ExchangeLRLiveGlue

/-!
# A parity scan compressed to a live interval

The first output value is obtained by scanning the old row once.
Thereafter the sliding window uses the preceding output entry and
at most three old entries. The scan also accumulates its output sum.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

structure Row where
  base : ℕ
  data : Array ℕ
  deriving Repr

def Row.span (x : Row) : Band := ⟨x.base, x.data.size⟩

def Row.get (x : Row) (r : ℕ) : ℕ :=
  if x.span.Covers r then read x.data ((r - x.base)/2) else 0

theorem Row.get_gap (x : Row) {i : ℕ} (hi : i < x.data.size) :
    x.get (x.span.gap i) = read x.data i := by
  rw [get, ite_eq_left (x.span.covers_gap hi)]
  exact congrArg (read x.data) (by simp only [Band.gap, span]; omega)

theorem Row.get_ne (x : Row) {r : ℕ} (hr : x.get r ≠ 0) : x.span.Covers r := by
  by_contra bad
  exact hr (ite_eq_right bad)

def seed (x : Row) (a r : ℕ) : ℕ :=
  Nat.foldTR x.data.size (fun i _ acc =>
    acc + if Edge a r (x.span.gap i) then read x.data i else 0) 0

private theorem sum_fold (f : ℕ → ℕ) (n : ℕ) :
    Nat.foldTR n (fun i _ acc => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  rw [← Nat.fold_eq_foldTR]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ih, Finset.sum_range_succ]

theorem seed_eq (x : Row) (a r : ℕ) : seed x a r = window x.get a r := by
  rw [window_sum x.get a r x.span.points
    (fun j hj => (x.span.mem_points j).mpr (x.get_ne hj)), Band.points,
    Finset.sum_image x.span.gap_injective.injOn, seed]
  refine (sum_fold (fun i => if Edge a r (x.span.gap i) then read x.data i else 0)
    x.data.size).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [x.get_gap (Finset.mem_range.mp hi)]

def entry (x : Row) (a lo : ℕ) (y : Array ℕ) : ℕ → ℕ
  | 0 => seed x a lo
  | i+1 =>
    let r := lo + 2*i
    read y i + x.get (r+2+a) +
      (if r+2 ≤ a then x.get (a-r-2) else 0) - (if a ≤ r then x.get (r-a) else 0)

/-- The pair records the output array and sum of its entries. -/
def scan (x : Row) (a lo n : ℕ) : Array ℕ × ℕ :=
  Nat.foldTR n (fun i _ z =>
    let v := entry x a lo z.1 i
    (z.1.push v, z.2 + v)) (#[], 0)

theorem scan_succ (x : Row) (a lo n : ℕ) :
    scan x a lo (n+1) =
      let z := scan x a lo n
      let v := entry x a lo z.1 n
      (z.1.push v, z.2 + v) := by
  simp only [scan, ← Nat.fold_eq_foldTR, Nat.fold_succ]

@[simp] theorem size_scan (x : Row) (a lo n : ℕ) : (scan x a lo n).1.size = n := by
  induction n with
  | zero => simp [scan, ← Nat.fold_eq_foldTR]
  | succ n ih => simp only [scan_succ, Array.size_push, ih]

theorem read_scan (x : Row) (a lo n : ℕ) {i : ℕ} (hi : i < n) :
    read (scan x a lo n).1 i = window x.get a (lo + 2*i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [scan_succ, read, Array.getElem?_push, size_scan]
    split
    next h =>
      subst i
      rw [Option.getD_some]
      cases n with
      | zero => rw [entry, seed_eq, Nat.mul_zero, Nat.add_zero]
      | succ n =>
        simp only [entry, ih (by omega : n < n+1)]
        rw [show lo + 2*(n+1) = lo + 2*n + 2 by omega, window_step]
    exact ih (by omega)

theorem scan_sum (x : Row) (a lo n : ℕ) :
    (scan x a lo n).2 = ∑ i ∈ Finset.range n, window x.get a (lo + 2*i) := by
  induction n with
  | zero => simp [scan, ← Nat.fold_eq_foldTR]
  | succ n ih =>
    have term := read_scan x a lo (n+1) (by omega : n < n+1)
    simp only [scan_succ, read, Array.getElem?_push, size_scan, ite_true, Option.getD_some] at term
    simp only [scan_succ, ih, Finset.sum_range_succ, term]

end ThreePlane.Compute.LR.Live
