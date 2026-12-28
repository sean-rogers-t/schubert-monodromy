module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two-row horizontal strip paths and their dynamic program

The state is the difference between the row lengths. Adding a horizontal
strip of size `a` puts `i` boxes in the second row and `a - i` in the first.
Its new lower row may extend only as far as the old upper row. This is
exactly `i ≤ min r a`, where `r` is the old difference. Ending at zero
forces a rectangle, without having to supply or guess its width.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

/-- All legal choices of second-row increments, ending at equal rows. -/
def Path : ℕ → List ℕ → Type
  | r, [] => if r = 0 then Unit else Empty
  | r, a :: t => Σ i : Fin (min r a + 1), Path (r + a - 2*i.val) t

instance finite_path (r : ℕ) (t : List ℕ) : Finite (Path r t) := by
  induction t generalizing r with
  | nil => rw [Path]; split <;> infer_instance
  | cons a t ih =>
    rw [Path]
    let _ (i : Fin (min r a + 1)) := ih (r + a - 2*i.val)
    infer_instance

/-- The entry at gap `r` counts continuations through a given suffix.
Each step uses only the preceding array. Entries outside the array are zero. -/
def table : List ℕ → Array ℕ
  | [] => #[1]
  | a :: t =>
    let x := table t
    Array.ofFn fun r : Fin (x.size + a) =>
      ∑ i ∈ Finset.range (min r.val a + 1), (x[r.val + a - 2*i]?).getD 0

def coeff (r : ℕ) (t : List ℕ) : ℕ := ((table t)[r]?).getD 0

/-- Number of paths from equal rows back to equal rows. -/
def count (t : List ℕ) : ℕ := coeff 0 t

@[simp] theorem size_table (t : List ℕ) : (table t).size = t.sum + 1 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [table, Array.size_ofFn, List.sum_cons, ih]
    omega

@[simp] theorem coeff_nil (r : ℕ) : coeff r [] = if r = 0 then 1 else 0 := by
  cases r with
  | zero => rfl
  | succ r => simp [coeff]

theorem coeff_eq_zero_of_lt {r : ℕ} {t : List ℕ} (h : t.sum < r) : coeff r t = 0 := by
  have e : (table t).size ≤ r := by rw [size_table]; omega
  simp only [coeff, Array.getElem?_eq_none e, Option.getD_none]

theorem coeff_cons (r a : ℕ) (t : List ℕ) :
    coeff r (a :: t) = ∑ i ∈ Finset.range (min r a + 1), coeff (r + a - 2*i) t := by
  by_cases h : r < (table (a :: t)).size
  · simp only [coeff, Array.getElem?_eq_getElem h, Option.getD_some]
    simp only [table, Array.getElem_ofFn]
  rw [size_table, List.sum_cons] at h
  rw [coeff_eq_zero_of_lt (by rw [List.sum_cons]; omega)]
  symm
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  exact coeff_eq_zero_of_lt (by omega)

theorem coeff_eq_card (r : ℕ) (t : List ℕ) :
    coeff r t = Nat.card (Path r t) := by
  induction t generalizing r with
  | nil =>
    rw [coeff_nil, Path]
    split <;> simp [Nat.card_eq_fintype_card]
  | cons a t ih =>
    rw [coeff_cons, Path, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => ih _

theorem count_eq_card (t : List ℕ) : count t = Nat.card (Path 0 t) :=
  coeff_eq_card 0 t

@[simp] theorem count_nil : count [] = 1 := rfl

theorem count_cons (a : ℕ) (t : List ℕ) : count (a :: t) = coeff a t := by
  simp [count, coeff_cons]

@[simp] theorem count_zero_cons (t : List ℕ) : count (0 :: t) = count t :=
  count_cons 0 t

@[simp] theorem count_singleton (a : ℕ) : count [a] = if a = 0 then 1 else 0 :=
  (count_cons a []).trans (coeff_nil a)

theorem count_fusion (a b : ℕ) (t : List ℕ) :
    count (a :: b :: t) =
      ∑ i ∈ Finset.range (min a b + 1), count ((a + b - 2*i) :: t) := by
  simp only [count_cons, coeff_cons]

/-- The two second-row choices when adding consecutive strips `a,b`. -/
private abbrev Pair (r a b : ℕ) :=
  Σ i : Fin (min r a + 1), Fin (min (r + a - 2*i.val) b + 1)

private theorem pair_ext {r a b : ℕ} {x y : Pair r a b}
    (h : x.1.val = y.1.val) (k : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨p,q⟩ := y
  have e : i = p := Fin.ext h
  subst p
  have e : j = q := Fin.ext k
  subst q
  rfl

/-- For fixed `k = i + j`, the lower endpoint for `i` changes from
`k - b` to `k - a` (truncated subtraction). Translate by this difference. -/
private def switch {r a b : ℕ} (x : Pair r a b) : Pair r b a :=
  let i := x.1.val
  let k := i + x.2.val
  let p := i + (k - a) - (k - b)
  ⟨⟨p, by
    have hi := x.1.isLt
    have hj := x.2.isLt
    dsimp [p,k,i]
    omega⟩, ⟨k - p, by
    have hi := x.1.isLt
    have hj := x.2.isLt
    dsimp [p,k,i]
    omega⟩⟩

private theorem switch_fst {r a b : ℕ} (x : Pair r a b) :
    (switch x).1.val = x.1.val + (x.1.val + x.2.val - a) -
      (x.1.val + x.2.val - b) := rfl

private theorem switch_sum {r a b : ℕ} (x : Pair r a b) :
    (switch x).1.val + (switch x).2.val = x.1.val + x.2.val := by
  have hi := x.1.isLt
  have hj := x.2.isLt
  dsimp [switch]
  omega

private theorem switch_switch {r a b : ℕ} (x : Pair r a b) :
    switch (switch x) = x := by
  have h : (switch (switch x)).1.val = x.1.val := by
    rw [switch_fst, switch_sum, switch_fst]
    have hj := x.2.isLt
    omega
  apply pair_ext h
  have e := switch_sum (switch x)
  rw [switch_sum x] at e
  omega

private theorem coeff_pair (r a b : ℕ) (t : List ℕ) :
    coeff r (a :: b :: t) = ∑ x : Pair r a b,
      coeff (r + a - 2*x.1.val + b - 2*x.2.val) t := by
  rw [Fintype.sum_sigma, coeff_cons, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_cons, ← Fin.sum_univ_eq_sum_range]

theorem coeff_swap (r a b : ℕ) (t : List ℕ) :
    coeff r (a :: b :: t) = coeff r (b :: a :: t) := by
  rw [coeff_pair, coeff_pair]
  let e : Pair r a b ≃ Pair r b a := ⟨switch, switch, switch_switch, switch_switch⟩
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h : (e x).1.val + (e x).2.val = x.1.val + x.2.val := switch_sum x
  have hi := x.1.isLt
  have hp := (e x).1.isLt
  congr 1
  omega

theorem coeff_perm {a b : List ℕ} (h : a.Perm b) (r : ℕ) : coeff r a = coeff r b := by
  induction h generalizing r with
  | nil => rfl
  | cons x _ ih =>
    rw [coeff_cons, coeff_cons]
    exact Finset.sum_congr rfl fun i _ => ih _
  | swap x y l => exact coeff_swap r y x l
  | trans _ _ ih jk => exact (ih r).trans (jk r)

theorem count_perm {a b : List ℕ} (h : a.Perm b) : count a = count b :=
  coeff_perm h 0

end ThreePlane.Compute.LR
