module

public import ThreeGlobal.ExchangeLRLiveState

/-!
# A two-pass executable scan

One left-to-right pass saves each prefix's two statistics and its
next weight. A right-to-left pass then uses precisely those saved
statistics to update the live row, starting at the empty suffix.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

structure Plan where
  left : Stats
  steps : List (Stats × ℕ)
  deriving Repr

def Plan.push (p : Plan) (a : ℕ) : Plan := ⟨p.left.add a, (p.left, a) :: p.steps⟩

def prepare (p : Stats) (t : List ℕ) : Plan := t.foldl Plan.push ⟨p, []⟩

def Plan.fold {α : Type} (x : Plan) (init : Stats → α) (step : Stats → ℕ → α → α) : α :=
  x.steps.foldl (fun z e => step e.1 e.2 z) (init x.left)

private theorem prepare_append (p : Stats) (t : List ℕ) (l : List (Stats × ℕ)) :
    t.foldl Plan.push ⟨p, l⟩ =
      ⟨(prepare p t).left, (prepare p t).steps ++ l⟩ := by
  induction t generalizing p l with
  | nil => rfl
  | cons a t ih =>
    simp only [prepare, List.foldl_cons, Plan.push]
    rw [ih (p.add a) ((p, a) :: l), ih (p.add a) [(p, a)]]
    simp

theorem fold_cons {α : Type} (init : Stats → α) (step : Stats → ℕ → α → α)
    (p : Stats) (a : ℕ) (t : List ℕ) :
    (prepare p (a :: t)).fold init step =
      step p a ((prepare (p.add a) t).fold init step) := by
  have e : prepare p (a :: t) =
      ⟨(prepare (p.add a) t).left, (prepare (p.add a) t).steps ++ [(p,a)]⟩ :=
    prepare_append (p.add a) t [(p,a)]
  rw [e]
  simp [Plan.fold]

theorem steps_length (p : Stats) (t : List ℕ) : (prepare p t).steps.length = t.length := by
  induction t generalizing p with
  | nil => rfl
  | cons a t ih =>
    change (t.foldl Plan.push ⟨p.add a, [(p,a)]⟩).steps.length = _
    rw [prepare_append]
    simp [ih]

def Plan.run (x : Plan) : State := x.fold start advance

theorem run_cons (p : Stats) (a : ℕ) (t : List ℕ) :
    (prepare p (a :: t)).run = advance p a (prepare (p.add a) t).run :=
  fold_cons start advance p a t

theorem run_exact (u v : List ℕ) : Exact u v (prepare (stats u) v).run := by
  induction v generalizing u with
  | nil => exact start_exact u
  | cons a v ih =>
    rw [run_cons]
    exact advance_exact (ih (a :: u))

def Plan.answer (x : Plan) : ℕ := x.run.row.get 0

/-- Two-row count with all rows restricted to completable parity intervals. -/
def solve (t : List ℕ) : ℕ := (prepare (stats []) t).answer

theorem solve_eq (t : List ℕ) : solve t = count t :=
  (run_exact [] t).value 0 (by simp)

theorem row_size_le (u v : List ℕ) :
    (prepare (stats u) v).run.row.data.size ≤ count (u ++ v) :=
  (run_exact u v).len_le

theorem row_mass_le (u v : List ℕ) :
    (prepare (stats u) v).run.mass ≤ count (u ++ v) :=
  (run_exact u v).mass_le

end ThreePlane.Compute.LR.Live
