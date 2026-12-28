module

public import ThreeGlobal.ExchangeSimplifyCommonAction
public import ThreeGlobal.ExchangeSimplifyObstruction
public import ThreeGlobal.ExchangeSimplifyOptimize

/-!
# One partition-only dimension reduction

Maximize the marked lengths for rows first and columns second. A strict
excess over the width gives an obstruction. Equality deletes one dimension
and preserves the entire classifier answer. This includes a full row or
column at a single label as well as equality attained by several labels.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Frame ThreePlane.Compute ThreePlane.Duality Algorithm.Extension Common

variable {d k n m : ℕ} {l : Partitions}

inductive Move where
  | stop
  | empty
  | next (k m : ℕ) (l : Partitions)
  deriving Repr, DecidableEq

def Move.Spec (k m : ℕ) (l : Partitions) : Move → Prop
  | .stop => True
  | .empty => Compute.classify k m l = .zero
  | .next u v r => u+v+1 = k+m ∧ ValidInput u v r ∧
      Compute.classify u v r = Compute.classify k m l

def row (k m : ℕ) (l : Partitions) : Move :=
  match k with
  | 0 => .stop
  | k+1 =>
    let a := rows (k+1) l
    match maximize a with
    | none => .stop
    | some x =>
      if m < x.value then .empty
      else if x.value = m then .next k m (write (erase a x.indices))
      else .stop

theorem row_spec (v : ValidInput k m l) : Move.Spec k m l (row k m l) := by
  cases k with
  | zero => trivial
  | succ k =>
    dsimp only [row]
    split
    · trivial
    next x h =>
      obtain ⟨pay,score⟩ := maximize_sound h
      split
      next over => exact classify_obstructed v pay (over.trans_eq score)
      split
      next hit =>
        have eq := classify_rows v (R := x.indices) ⟨pay,score.symm.trans hit⟩
        refine ⟨by omega,?_,eq⟩
        by_contra bad
        obtain ⟨e,he⟩ := (classify_failure ..).mpr bad
        exact ((classify_failure ..).mp ⟨e,eq.symm.trans he⟩) v
      trivial

theorem row_stop (k m : ℕ) (l : Partitions) :
    row (k+1) m l = .stop ↔
      ∀ r, cost r = k → value (rows (k+1) l) r < m := by
  dsimp only [row]
  split
  next h =>
    refine ⟨fun _ r pay => ?_,fun _ => rfl⟩
    obtain ⟨x,hx,_⟩ := maximize_complete (rows (k+1) l) r pay
    rw [h] at hx
    contradiction
  next x h =>
    obtain ⟨pay,score⟩ := maximize_sound h
    constructor
    · intro stop r ok
      obtain ⟨y,hy,le⟩ := maximize_complete (rows (k+1) l) r ok
      rw [h,Option.some.injEq] at hy
      subst y
      split at stop
      · contradiction
      split at stop
      · contradiction
      omega
    intro small
    have := small x.indices pay
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem row_empty (k m : ℕ) (l : Partitions) :
    row (k+1) m l = .empty ↔
      ∃ r, cost r = k ∧ m < value (rows (k+1) l) r := by
  dsimp only [row]
  split
  next h =>
    refine ⟨fun impossible => by contradiction,?_⟩
    rintro ⟨r,pay,_⟩
    obtain ⟨x,hx,_⟩ := maximize_complete (rows (k+1) l) r pay
    rw [h] at hx
    contradiction
  next x h =>
    obtain ⟨pay,score⟩ := maximize_sound h
    constructor
    · intro hit
      split at hit
      next over => exact ⟨x.indices,pay,over.trans_eq score⟩
      split at hit <;> contradiction
    rintro ⟨r,ok,over⟩
    obtain ⟨y,hy,le⟩ := maximize_complete (rows (k+1) l) r ok
    rw [h,Option.some.injEq] at hy
    subst y
    exact ite_eq_left (over.trans_le le)

/-- A full row at any label always triggers an obstruction or a reduction. -/
theorem full_row {i : Fin l.length} (first : rows (k+1) l i 0 = m) :
    row (k+1) m l ≠ .stop := by
  let r : Fin l.length → Fin (k+1) := fun j => if j = i then 0 else Fin.last k
  have pay : cost r = k := by
    have eq (j) : k - (r j).val = if j = i then k else 0 := by
      by_cases e : j = i <;> simp [r,e]
    simp [cost,eq]
  have below : m ≤ value (rows (k+1) l) r := by
    have eq : rows (k+1) l i (r i) = m := by simpa [r] using first
    exact eq.symm.le.trans (Finset.single_le_sum (f := fun j => rows (k+1) l j (r j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact fun h => (not_lt.mpr below) ((row_stop ..).mp h r pay)

def Move.transpose : Move → Move
  | .stop => .stop
  | .empty => .empty
  | .next u v r => .next v u (dual u v r)

theorem Move.Spec.transpose {z : Move} (v : ValidInput k m l)
    (s : Move.Spec m k (dual k m l) z) : Move.Spec k m l z.transpose := by
  cases z with
  | stop => trivial
  | empty => exact (classify_dual v).symm.trans s
  | next u w r =>
    obtain ⟨size,good,eq⟩ := s
    exact ⟨by omega,dual_valid good,(classify_dual good).trans (eq.trans (classify_dual v))⟩

def step (k m : ℕ) (l : Partitions) : Move :=
  if k = 0 ∨ m = 0 then .stop
  else match row k m l with
    | .stop => (row m k (dual k m l)).transpose
    | x => x

theorem step_spec (v : ValidInput k m l) : Move.Spec k m l (step k m l) := by
  rw [step]
  split
  · trivial
  have s := row_spec v
  cases h : row k m l with
  | stop => exact (row_spec (dual_valid v)).transpose v
  | empty => rw [h] at s; exact s
  | next => rw [h] at s; exact s

theorem step_stop (k m : ℕ) (l : Partitions) :
    step (k+1) (m+1) l = .stop ↔
      (∀ r, cost r = k → value (rows (k+1) l) r < m+1) ∧
      (∀ r, cost r = m → value (rows (m+1) (dual (k+1) (m+1) l)) r < k+1) := by
  rw [← row_stop,← row_stop,step,ite_eq_right (by omega)]
  cases row (k+1) (m+1) l <;> cases row (m+1) (k+1) (dual (k+1) (m+1) l) <;>
    simp [Move.transpose]

end ThreePlane.Exchange.Simplify
