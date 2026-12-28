module

public import ThreeGlobal.ExchangeLRRepeatSymmetry

/-!
# Reuse the first arm of every input type

Store one representative for each label in an array. The traversal
visits its whole arm before later copies and a nonnegative value at
the representative makes the duplicate interval a singleton, subject
to whatever additional bounds the caller supplies.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm Algorithm.Joint.Fast

variable {ι : Type} {n : ℕ} {x r : VectorZ ι n}

structure Plan (ι : Type) where
  rep : ι → ι

def copied (P : Plan ι) : ArmVertex ι n → ArmVertex ι n
  | none => none
  | some (i,t) => some (P.rep i,t)

def pin (P : Plan ι) (base : Limits ι n) : Limits ι n := fun b y =>
  let value := y (copied P (armSource b))
  let band := base b y
  if 0 ≤ value then (max band.1 value, min band.2 value) else band

theorem pin_available (P : Plan ι) (hp : ∀ i, row r (P.rep i) = row r i)
    {base : Limits ι n} (group : Grouped r x)
    (avail : ∀ b y, Agrees y x →
      (base b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (base b y).2)
    (b : ArmArrow ι n) (y : VectorZ ι n) (a : Agrees y x) :
    (pin P base b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (pin P base b y).2 := by
  have h := avail b y a
  have e (v : ArmVertex ι n) : x (copied P v) = x v := by
    rcases v with _|⟨i,t⟩
    · rfl
    exact congrFun (group _ _ (hp i)) t
  dsimp only [pin]
  split
  next g =>
    have eq := (a _ g).trans (e _)
    exact ⟨max_le h.1 eq.le,le_min h.2 eq.ge⟩
  exact h

variable [Fintype ι] [Encodable ι]

def first (r : VectorZ ι n) (i : ι) : ι :=
  ((Projection.enum ι).find? fun j => decide (row r j = row r i)).getD i

theorem first_eq (r : VectorZ ι n) (i : ι) : row r (first r i) = row r i := by
  unfold first
  cases h : (Projection.enum ι).find? fun j => decide (row r j = row r i) with
  | some j =>
    have t := List.find?_some h
    exact of_decide_eq_true t
  | none => rfl

@[noinline] def plan (r : VectorZ ι n) : Plan ι :=
  let e := Encodable.fintypeEquivFin (α := ι)
  let table := Array.ofFn fun j => first r (e.symm j)
  ⟨fun i => table[(e i).val]'(by simp [table])⟩

theorem plan_eq (r : VectorZ ι n) (i : ι) : row r ((plan r).rep i) = row r i := by
  simpa only [plan,Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] using first_eq r i

def limits (r : VectorZ ι n) (base : Limits ι n) : Limits ι n := pin (plan r) base

theorem available {base : Limits ι n} (group : Grouped r x)
    (avail : ∀ b y, Agrees y x →
      (base b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (base b y).2)
    (b : ArmArrow ι n) (y : VectorZ ι n) (a : Agrees y x) :
    (limits r base b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (limits r base b y).2 :=
  pin_available (plan r) (plan_eq r) group avail b y a

end ThreePlane.Compute.LR.Repeat
