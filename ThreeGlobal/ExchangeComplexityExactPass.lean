module

public import ThreeGlobal.ExchangeComplexityExactBands

/-!
# Pieri transport on one band

A horizontal strip sweep and the inverse differences need only the
multiplier rows of the current height. All output columns remain available
throughout these passes. The common counter charges vector cells in the
same way as the full-grid implementation.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Exact

variable {k m : ℕ} {x y p z : Part k m} {r : Fin k}

/-- Replace selected rows of a table, preserving other rows and charging
only the replacements. -/
@[noinline] def fill (xs : List (Part k m)) (f : Part k m → Vector × ℕ)
    (acc : Table × ℕ) : Table × ℕ :=
  xs.foldl (fun a p =>
    let v := f p
    (a.1.insert (key p) v.1,a.2 + v.2)) acc

theorem fill_read (xs : List (Part k m)) (f : Part k m → Vector × ℕ)
    (acc : Table × ℕ) (y : Part k m) :
    atRow (fill xs f acc).1 y = if y ∈ xs then (f y).1 else atRow acc.1 y := by
  unfold atRow fill
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Std.HashMap.getD_insert,beq_iff_eq,key_injective.eq_iff,
      List.mem_cons]
    by_cases e : x = y
    · subst x; simp
    simp [e,Ne.symm e]

theorem fill_cost (xs : List (Part k m)) (f : Part k m → Vector × ℕ)
    (acc : Table × ℕ) {b : ℕ} (ub : ∀ y, (f y).2 ≤ b) :
    (fill xs f acc).2 ≤ acc.2 + xs.length * b := by
  unfold fill
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    apply (ih _).trans
    dsimp only
    have := ub x
    omega

@[noinline] def forward (I : Index k m) (ps : List (Part k m)) (T : Table) :=
  let charge := Sweep.visits I
  fill ps (fun p => (Sweep.horizontal I (entry T p),charge)) (∅,0)

theorem first (I : Index k m) (T : Table) (knew : Known x r.val T)
    (positive : ¬below (r.val+1) y) (tail : ∀ j, r < j → get y j = 0)
    (grade : size z = size y + size x) :
    SliceOK x y z r r.val (forward I (band I r.val) T).1 := by
  intro p c
  have e := Atlas.first I T knew tail grade p c
  rw [entry,atRow,Atlas.forward,stored] at e
  rw [entry,forward,fill_read,ite_eq_left (in_cone I positive c)]
  exact e

@[noinline] def difference (I : Index k m) (ps : List (Part k m)) (i : Fin k)
    (acc : Table × ℕ) :=
  let charge := I.items.length
  fill ps (fun p =>
    let other := if ok : Fits p i then atRow acc.1 (bump p i ok) else ∅
    (memo I.items (fun z => entry acc.1 p z - atPart other z),charge)) (∅,acc.2)

theorem read_difference (I : Index k m) {ps : List (Part k m)} (mem : p ∈ ps) (i : Fin k)
    (acc : Table × ℕ) (z : Part k m) :
    entry (difference I ps i acc).1 p z = entry acc.1 p z -
      if ok : Fits p i then entry acc.1 (bump p i ok) z else 0 := by
  rw [entry,difference,fill_read,ite_eq_left mem]
  dsimp only
  rw [memo_at,I.items_eq,ite_eq_left (mem_parts z)]
  split
  · rfl
  simp [atPart]

def backward (I : Index k m) (ps : List (Part k m)) :
    (a : ℕ) → a ≤ k → Table × ℕ → Table × ℕ
  | 0, _, acc => acc
  | a+1, h, acc => backward I ps a (by omega) (difference I ps ⟨a,h⟩ acc)

theorem undo (I : Index k m) (positive : ¬below (r.val+1) y)
    (tail : ∀ j, r < j → get y j = 0) (grade : size z = size y + size x)
    (a : ℕ) (ha : a ≤ r.val) (acc : Table × ℕ) (known : SliceOK x y z r a acc.1) :
    SliceOK x y z r 0 (backward I (band I r.val) a (ha.trans r.isLt.le) acc).1 := by
  induction a generalizing acc with
  | zero => exact known
  | succ a ih =>
    let j : Fin k := ⟨a,ha.trans r.isLt.le⟩
    have hi : j < r := ha
    rw [backward]
    apply ih (Nat.le_of_succ_le ha)
    intro p c
    rw [read_difference I (in_cone I positive c),known p c]
    change partialRow x z r (j.val+1) p - _ = _
    rw [balance c tail grade hi]
    split
    next ok => rw [known _ (c.raise hi ok),Nat.add_sub_cancel]
    exact Nat.sub_zero _

def transport (I : Index k m) (r : Fin k) (T : Table) : Table × ℕ :=
  let ps := band I r.val
  backward I ps r.val r.isLt.le (forward I ps T)

theorem transport_eq (I : Index k m) {T : Table} (knew : Known x r.val T)
    (positive : ¬below (r.val+1) y) (tail : ∀ j, r < j → get y j = 0)
    (grade : size z = size y + size x) :
    entry (transport I r T).1 (cut y r) z = binary y x z := by
  have c : Cone y r (cut y r) := by
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [get_cut,ite_eq_right (not_lt.mpr hj)]
    rw [get_cut,ite_eq_left hj]
  exact (undo I positive tail grade r.val le_rfl (forward I (band I r.val) T)
    (first I T knew positive tail grade) _ c).trans (collapse tail grade)

theorem backward_cost (I : Index k m) (ps : List (Part k m))
    (a : ℕ) (ha : a ≤ k) (acc : Table × ℕ) :
    (backward I ps a ha acc).2 ≤ acc.2 + a * (ps.length * (k+m).choose k) := by
  induction a generalizing acc with
  | zero => simp [backward]
  | succ a ih =>
    rw [backward]
    apply (ih _ _).trans
    have h : (difference I ps ⟨a,ha⟩ acc).2 ≤ acc.2 + ps.length * (k+m).choose k :=
      fill_cost _ _ _ fun _ => le_of_eq (by rw [I.items_eq,parts_length])
    exact (Nat.add_le_add_right h _).trans_eq (by ring)

theorem transport_cost (I : Index k m) (r : Fin k) (T : Table) :
    (transport I r T).2 ≤ (band I r.val).length * (2*k*(k+m).choose k) := by
  let ps := band I r.val
  have h : (forward I ps T).2 ≤ 0 + ps.length * ((k+1)*(k+m).choose k) :=
    fill_cost _ _ _ fun _ => (Sweep.visits_eq I).le
  apply (backward_cost I ps r.val r.isLt.le (forward I ps T)).trans
  apply (Nat.add_le_add_right h _).trans
  calc
    _ = ps.length * ((k+1+r.val)*(k+m).choose k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

end ThreePlane.Compute.LR.Product.Atlas.Exact
