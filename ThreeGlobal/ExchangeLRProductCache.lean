module

public import ThreeGlobal.ExchangeLRProductPlan
public import ThreeGlobal.ExchangeLRProductEnum
public import Std.Data.HashMap.Lemmas

/-!
# A finite coefficient table

A row is indexed by the list of row lengths of the output partition.
Only the required total area is stored. The default value on all
other areas is zero. Rows needed for a single multiplication are
computed in order of increasing `level` and stored by the same keys.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

abbrev Vector := Std.HashMap (List ℕ) ℕ
abbrev Table := Std.HashMap (List ℕ) Vector

def key (x : Part k m) := List.ofFn (get x)

theorem key_injective : Function.Injective (key (k := k) (m := m)) :=
  fun _ _ h => get_injective (List.ofFn_injective h)

def atPart (v : Vector) (x : Part k m) := v.getD (key x) 0

def atRow (T : Table) (x : Part k m) : Vector := T.getD (key x) ∅

def entry (T : Table) (x z : Part k m) := atPart (atRow T x) z

def memo (xs : List (Part k m)) (f : Part k m → ℕ) : Vector :=
  xs.foldr (fun z v => v.insert (key z) (f z)) ∅

theorem memo_at (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m) :
    atPart (memo xs f) z = if z ∈ xs then f z else 0 := by
  induction xs with
  | nil => simp [atPart,memo]
  | cons x xs ih =>
    have e : memo (x :: xs) f = (memo xs f).insert (key x) (f x) := rfl
    simp only [e, atPart, Std.HashMap.getD_insert, beq_iff_eq, key_injective.eq_iff]
    by_cases h : x = z
    · subst x; simp
    rw [ite_eq_right h]
    simp only [List.mem_cons, Ne.symm h, false_or]
    exact ih

def graded (xs : List (Part k m)) (b : ℕ) (f : Part k m → ℕ) : Vector :=
  memo (xs.filter fun z => size z = b) f

theorem graded_at_on {l : List (Part k m)} {b : ℕ} (ar : b = (l.map size).sum)
    {f : Part k m → ℕ} (h : ∀ z, size z = b → f z = product l z) (z : Part k m) :
    atPart (graded (parts k m) b f) z = product l z := by
  rw [graded, memo_at]
  split
  next ok => exact h z (of_decide_eq_true (List.mem_filter.mp ok).2)
  next bad =>
    symm
    apply product_vanish
    intro e
    exact bad (List.mem_filter.mpr ⟨mem_parts z, decide_eq_true (e.symm.trans ar.symm)⟩)

theorem graded_at {l : List (Part k m)} {b : ℕ} (ar : b = (l.map size).sum)
    {f : Part k m → ℕ} (h : ∀ z, f z = product l z) (z : Part k m) :
    atPart (graded (parts k m) b f) z = product l z :=
  graded_at_on ar (fun u _ => h u) z

def needed (y x : Part k m) : Prop := size x ≤ size y ∧ level x ≤ level y

instance (y x : Part k m) : Decidable (needed y x) := by unfold needed; infer_instance

def schedule (xs : List (Part k m)) (y : Part k m) : List (Part k m) :=
  (xs.filter fun x => needed y x).mergeSort (fun x z => level x ≤ level z)

theorem mem_schedule (y x : Part k m) :
    x ∈ schedule (parts k m) y ↔ needed y x := by
  simp [schedule,mem_parts]

theorem ordered (xs : List (Part k m)) (y : Part k m) :
    (schedule xs y).Pairwise fun a b => level a ≤ level b := by
  have h := List.pairwise_mergeSort (le := fun a b : Part k m => decide (level a ≤ level b))
    (fun _ _ _ u v => decide_eq_true (le_trans (of_decide_eq_true u) (of_decide_eq_true v)))
    (fun a b => by simp [le_total]) (xs.filter fun x => needed y x)
  simpa only [schedule,decide_eq_true_eq] using h

/-- The accumulated degree and one vector of coefficients. -/
structure State where
  degree : ℕ
  data : Vector

def Correct (v : State) (l : List (Part k m)) : Prop :=
  v.degree = (l.map size).sum ∧ ∀ z, atPart v.data z = product l z

def seed (x : Part k m) : State :=
  ⟨size x,(∅ : Vector).insert (key x) 1⟩

theorem seed_at (x z : Part k m) :
    atPart (seed x).data z = if x = z then 1 else 0 := by
  simp only [atPart,seed,Std.HashMap.getD_insert,Std.HashMap.getD_empty,
    beq_iff_eq,key_injective.eq_iff]

theorem seed_correct (F : Factor k m) (x : Part k m) : Correct (seed x) [x] :=
  ⟨rfl,fun z => (seed_at x z).trans (product_single F x z).symm⟩

theorem seed_empty : Correct (seed (emptyPart k m)) ([] : List (Part k m)) := by
  refine ⟨size_emptyPart k m,fun z => ?_⟩
  simp only [seed_at, product_nil, eq_comm (a := emptyPart k m), empty_iff]

/-- Compute one entire new row, with previously computed rows in `T`. -/
def record (xs : List (Part k m)) (S : Finset (Part k m)) (v : State)
    (T : Table) (x : Part k m) : Table :=
  let f := plan S v.degree (atPart v.data) (entry T) x
  T.insert (key x) (graded xs (size x + v.degree) f)

theorem record_eq (F : Factor k m) {l : List (Part k m)} {v : State} (good : Correct v l)
    {T : Table} {x : Part k m}
    (prev : ∀ w, level w < level x → size w ≤ size x → ∀ z, entry T w z = product (w :: l) z)
    (z : Part k m) :
    entry (record (parts k m) (states k m) v T x) x z = product (x :: l) z := by
  rw [entry, atRow, record]
  dsimp only
  rw [Std.HashMap.getD_insert_self]
  apply graded_at_on (by rw [good.1, List.map_cons, List.sum_cons])
  intro u ar
  rw [plan_eq _ _ _ _ _ _ ar.symm]
  exact update_eq F l (states_eq k m) good.2 prev u

theorem record_ne (xs : List (Part k m)) (S : Finset (Part k m)) (v : State) (T : Table)
    {x y : Part k m} (ne : x ≠ y) (z : Part k m) :
    entry (record xs S v T x) y z = entry T y z := by
  rw [entry,atRow,record]
  dsimp only
  simp only [Std.HashMap.getD_insert, beq_iff_eq, ite_eq_right (key_injective.ne ne)]
  rfl

end ThreePlane.Compute.LR.Product
