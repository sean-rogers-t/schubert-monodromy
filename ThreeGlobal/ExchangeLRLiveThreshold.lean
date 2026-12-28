module

public import ThreeGlobal.ExchangeLRLiveValues

/-!
# A threshold scan with bounded temporary counts

Refuse an oversized row before allocating it. Also stop when the
sum of the new row is too large. This stronger guard keeps even the
last row sum at most the square of the requested threshold.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

structure Trial where
  result : Option State
  work : ℕ
  widest : ℕ
  largest : ℕ
  deriving Repr

def Trial.initial (cap : ℕ) (p : Stats) : Trial :=
  let n := (band p (stats [])).len
  if n ≤ cap then ⟨some (start p), n, n, n⟩ else ⟨none, 0, 0, 0⟩

def Trial.next (cap : ℕ) (p : Stats) (a : ℕ) (x : Trial) : Trial :=
  match x.result with
  | none => x
  | some z =>
    let n := (band p (z.right.add a)).len
    if n ≤ cap then
      let y := advance p a z
      ⟨if y.mass ≤ cap then some y else none,
        x.work + visits z.row.data.size n, max x.widest n, max x.largest y.mass⟩
    else {x with result := none}

def Plan.trial (x : Plan) (cap : ℕ) : Trial :=
  x.fold (Trial.initial cap) (Trial.next cap)

structure Trial.Spec (x : Trial) (cap : ℕ) (u v : List ℕ) : Prop where
  work : x.work ≤ (2*v.length + 1) * cap
  width : x.widest ≤ cap
  mass : x.largest ≤ cap * cap
  fail : x.result = none → cap < count (u ++ v)
  good : ∀ z, x.result = some z → Exact u v z ∧ z.mass ≤ cap ∧ z.row.data.size ≤ cap

variable {u v : List ℕ} {x : Trial} {cap : ℕ}

theorem Trial.initial_spec (cap : ℕ) (u : List ℕ) :
    (Trial.initial cap (stats u)).Spec cap u [] := by
  simp only [initial]
  split
  next h =>
    have hh : cap ≤ cap*cap := Nat.le_mul_self _
    refine ⟨by simpa using h, h, h.trans hh, by simp, ?_⟩
    intro z e
    cases Option.some.inj e
    exact ⟨start_exact u, h, by simpa [start] using h⟩
  next h =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fun _ => lt_of_lt_of_le (lt_of_not_ge h) (band_len_le u []), by simp⟩

theorem Trial.next_spec {a : ℕ} (h : x.Spec cap (a :: u) v) :
    (x.next cap (stats u) a).Spec cap u (a :: v) := by
  have more : x.work + 2*cap ≤ (2*(a :: v).length + 1)*cap := by
    rw [List.length_cons, show 2*(v.length+1)+1 = (2*v.length+1)+2 by omega, Nat.add_mul]
    exact Nat.add_le_add_right h.work _
  have weak : x.work ≤ (2*(a :: v).length + 1)*cap := by omega
  rw [next]
  cases e : x.result with
  | none =>
    refine ⟨weak, h.width, h.mass, ?_, by simp [e]⟩
    rw [← move u v a]
    exact fun _ => h.fail e
  | some z =>
    obtain ⟨hz, lim, size⟩ := h.good z e
    let y := advance (stats u) a z
    let n := (band (stats u) (z.right.add a)).len
    have spec : Exact u (a :: v) y := advance_exact hz
    have len : y.row.data.size = n := by simp [y, advance, n]
    have le : n ≤ count (u ++ (a :: v)) := len ▸ spec.len_le
    simp only
    split
    next hn =>
      have ok : n ≤ cap := hn
      have cost : x.work + visits z.row.data.size n ≤ (2*(a :: v).length + 1)*cap := by
        apply le_trans _ more
        rw [visits]
        split <;> omega
      have sum : y.mass ≤ cap*cap :=
        (hz.advance_mass_le (stats u) a).trans
          (Nat.mul_le_mul (len.trans_le ok) lim)
      refine ⟨cost, max_le h.width ok, max_le h.mass sum, ?_, ?_⟩
      · change (if y.mass ≤ cap then some y else none) = none → _
        split
        · simp
        next high => exact fun _ => lt_of_lt_of_le (lt_of_not_ge high) spec.mass_le
      intro z'
      change (if y.mass ≤ cap then some y else none) = some z' → _
      split
      next low =>
        intro eq
        cases Option.some.inj eq
        exact ⟨spec, low, len.trans_le ok⟩
      simp
    next hn =>
      exact ⟨weak, h.width, h.mass,
        fun _ => lt_of_lt_of_le (lt_of_not_ge hn) le, by simp⟩

theorem trial_spec (cap : ℕ) (u v : List ℕ) :
    ((prepare (stats u) v).trial cap).Spec cap u v := by
  induction v generalizing u with
  | nil => exact Trial.initial_spec cap u
  | cons a v ih =>
    rw [Plan.trial, fold_cons]
    exact Trial.next_spec (ih (a :: u))

/-- A report of the actual bounded scan. The first refused row, if
any, is included in the work only when it was built. -/
def trial (cap : ℕ) (t : List ℕ) : Trial := (prepare (stats []) t).trial cap

def threshold (cap : ℕ) (t : List ℕ) : Option ℕ :=
  (trial cap t).result.map (fun z => z.row.get 0)

theorem threshold_eq (cap : ℕ) (t : List ℕ) :
    threshold cap t = if count t ≤ cap then some (count t) else none := by
  have h : (trial cap t).Spec cap [] t := trial_spec cap [] t
  rw [threshold]
  cases e : (trial cap t).result with
  | none =>
    have high : cap < count t := h.fail e
    rw [ite_eq_right (not_le.mpr high)]
    rfl
  | some z =>
    obtain ⟨hz, hm, _⟩ := h.good z e
    have d : z.row.get 0 = count t := hz.value _ (by simp)
    have low : count t ≤ cap := d ▸ ((hz.get_le_mass 0).trans hm)
    rw [ite_eq_left low, Option.map_some]
    exact congrArg some d

theorem trial_bounds (cap : ℕ) (t : List ℕ) :
    (trial cap t).work ≤ (2*t.length+1)*cap ∧
    (trial cap t).widest ≤ cap ∧ (trial cap t).largest ≤ cap*cap :=
  let h := trial_spec cap [] t
  ⟨h.work, h.width, h.mass⟩

end ThreePlane.Compute.LR.Live
