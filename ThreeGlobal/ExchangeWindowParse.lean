module

public import ThreeGlobal.ExchangeWindowLetters

/-! Partition the ordered distance values at the transitive thresholds. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

def gap (cut : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | b::bs => if cut b then 0 else gap cut bs + 1

variable {bs : List ℕ} {cut : ℕ → Bool} {j : ℕ}

theorem gap_eq (le : j ≤ bs.length)
    (before : ∀ i < j, cut (atIndex bs i) ≠ true)
    (stop : j < bs.length → cut (atIndex bs j) = true) :
    gap cut bs = j := by
  induction j generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [gap,ite_eq_left (show cut b = true from stop (by simp))]
  | succ j ih =>
    cases bs with
    | nil => simp at le
    | cons b bs =>
      have first : cut b ≠ true := before 0 (Nat.succ_pos _)
      rw [gap,ite_eq_right first]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ le)
        (fun i h => before (i+1) (Nat.succ_lt_succ h))
        (fun h => stop (Nat.succ_lt_succ h)))

def parse (cut : ℕ → Bool) (test : Probe) (L : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, b::tail =>
    let j := gap cut tail + 1
    (letters test L j (b::tail),j) :: parse cut test L fuel ((b::tail).drop j)

def recover (cut : ℕ → Bool) (test : Probe) (L : ℕ) (bs : List ℕ) :=
  parse cut test L bs.length bs

theorem parse_step {test : Probe} {fuel L : ℕ} (lo : 1 ≤ j) (le : j ≤ bs.length)
    (before : ∀ i, 1 ≤ i → i < j → cut (atIndex bs i) ≠ true)
    (stop : j < bs.length → cut (atIndex bs j) = true) :
    parse cut test L (fuel+1) bs =
      (letters test L j bs,j) :: parse cut test L fuel (bs.drop j) := by
  cases bs with
  | nil => simp at le; omega
  | cons b bs =>
    cases j with
    | zero => omega
    | succ j =>
      have h : gap cut bs = j :=
        gap_eq (Nat.le_of_succ_le_succ le)
          (fun i hi => before (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi))
          (fun lt => stop (Nat.succ_lt_succ lt))
      rw [parse]
      simp only [h]

end ThreePlane.Exchange.Wreath.Local
