module

public import ThreeGlobal.ExchangeLRLiveRun

/-!
# Precomputing the array work without allocating any rows

The counter charges the initialization size, each iteration that
appends a new entry, and each old entry visited by a first-window
scan. The remaining setup is a constant amount of arithmetic per
label. We do not count memory management or bit-level operations.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

/-- A nonempty row calls the seed scan exactly once. -/
def visits (old new : ℕ) : ℕ := new + if new = 0 then 0 else old

structure Budget where
  right : Stats
  last : ℕ
  widest : ℕ
  work : ℕ
  deriving Repr, DecidableEq

def Budget.starting (p : Stats) : Budget :=
  let len := (band p (stats [])).len
  ⟨stats [], len, len, len⟩

def Budget.update (p : Stats) (a : ℕ) (z : Budget) : Budget :=
  let q := z.right.add a
  let len := (band p q).len
  ⟨q, len, max z.widest len, z.work + visits z.last len⟩

def Plan.estimate (x : Plan) : Budget := x.fold Budget.starting Budget.update

theorem estimate_cons (p : Stats) (a : ℕ) (t : List ℕ) :
    (prepare p (a :: t)).estimate = Budget.update p a (prepare (p.add a) t).estimate :=
  fold_cons Budget.starting Budget.update p a t

/-- Separate instrumentation reads the sizes of the arrays actually built. -/
structure Measured where
  state : State
  widest : ℕ
  work : ℕ

def Measured.starting (p : Stats) : Measured :=
  let y := start p
  ⟨y, y.row.data.size, y.row.data.size⟩

def Measured.update (p : Stats) (a : ℕ) (z : Measured) : Measured :=
  let y := advance p a z.state
  ⟨y, max z.widest y.row.data.size, z.work + visits z.state.row.data.size y.row.data.size⟩

def Measured.budget (z : Measured) : Budget :=
  ⟨z.state.right, z.state.row.data.size, z.widest, z.work⟩

def Plan.measured (x : Plan) : Measured := x.fold Measured.starting Measured.update

theorem measured_eq (p : Stats) (t : List ℕ) :
    (prepare p t).measured.state = (prepare p t).run ∧
    (prepare p t).measured.budget = (prepare p t).estimate := by
  induction t generalizing p with
  | nil =>
    refine ⟨rfl, ?_⟩
    change (Measured.starting p).budget = Budget.starting p
    simp [Measured.budget, Measured.starting, Budget.starting, start]
  | cons a t ih =>
    have hm : (prepare p (a :: t)).measured =
        Measured.update p a (prepare (p.add a) t).measured :=
      fold_cons Measured.starting Measured.update p a t
    rw [hm, run_cons, estimate_cons, ← (ih (p.add a)).2, ← (ih (p.add a)).1]
    refine ⟨rfl, ?_⟩
    simp [Measured.budget, Measured.update, Budget.update, advance]

theorem estimate_last (u v : List ℕ) :
    (prepare (stats u) v).estimate.last = (band (stats u) (stats v)).len := by
  rw [← (measured_eq (stats u) v).2, Measured.budget]
  change (prepare (stats u) v).measured.state.row.span.len = _
  rw [(measured_eq (stats u) v).1, (run_exact u v).span]

theorem widest_cons (u : List ℕ) (a : ℕ) (v : List ℕ) :
    (prepare (stats u) (a :: v)).estimate.widest =
      max (prepare (stats (a :: u)) v).estimate.widest
        (band (stats u) (stats (a :: v))).len := by
  rw [← estimate_last, estimate_cons]
  rfl

theorem widest_le (u v : List ℕ) :
    (prepare (stats u) v).estimate.widest ≤ count (u ++ v) := by
  induction v generalizing u with
  | nil => exact band_len_le u []
  | cons a v ih =>
    rw [widest_cons]
    exact max_le ((ih (a :: u)).trans_eq (move u v a)) (band_len_le u (a :: v))

theorem work_bound (p : Stats) (t : List ℕ) :
    let b := (prepare p t).estimate
    b.last ≤ b.widest ∧ b.work ≤ (2*t.length + 1) * b.widest := by
  induction t generalizing p with
  | nil =>
    change (Budget.starting p).last ≤ _ ∧ (Budget.starting p).work ≤ _
    simp [prepare, Plan.estimate, Plan.fold, Budget.starting]
  | cons a t ih =>
    let b := (prepare (p.add a) t).estimate
    let k := (band p (b.right.add a)).len
    have lo : b.last ≤ b.widest := (ih (p.add a)).1
    have prev : b.work ≤ (2*t.length + 1) * max b.widest k :=
      (ih (p.add a)).2.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    rw [estimate_cons, List.length_cons]
    change k ≤ max b.widest k ∧
      b.work + visits b.last k ≤ (2*(t.length+1)+1) * max b.widest k
    refine ⟨le_max_right .., ?_⟩
    rw [show 2*(t.length+1)+1 = (2*t.length+1)+2 by omega, Nat.add_mul, visits]
    split <;> omega

def width (t : List ℕ) := (prepare (stats []) t).estimate.widest

def charge (t : List ℕ) := (prepare (stats []) t).estimate.work

theorem width_le (t : List ℕ) : width t ≤ count t := widest_le [] t

theorem charge_le_width (t : List ℕ) :
    charge t ≤ (2*t.length+1) * width t := (work_bound (stats []) t).2

theorem charge_le (t : List ℕ) :
    charge t ≤ (2*t.length+1) * count t :=
  (charge_le_width t).trans (Nat.mul_le_mul_left _ (width_le t))

end ThreePlane.Compute.LR.Live
