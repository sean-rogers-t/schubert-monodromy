module

public import ThreeGlobal.ExchangeComplexityStripPlan

/-!
# Degree and binary support with sparse horizontal strips

The choice between signed recursion and triangular elimination uses the
new strip cap. The smaller reservation is available independently at
each signed node. In particular the new uniform budget is at most the
previous one, even when a different method wins the comparison.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Dyadic

open Create (branchFactor)
open Hybrid (height width)

variable {k m : ℕ}

def limit (k m h : ℕ) :=
  min (branchFactor h * cap k m) (2 * (k+m).choose k * width k m ^ 2)

def budget (k m : ℕ) := limit k m k

theorem budget_old (k m : ℕ) : budget k m ≤ Hybrid.budget k m :=
  min_le_min (Nat.mul_le_mul_left _ (cap_old k m)) le_rfl

theorem budget_sparse (k m : ℕ) :
    budget k m ≤ branchFactor k * (width k m * (1 + 2^k) * depth m ^ k) :=
  (min_le_left ..).trans (Nat.mul_le_mul_left _ (cap_sparse k m))

theorem limit_le (y : Part k m) : limit k m (height y) ≤ budget k m :=
  min_le_min (Nat.mul_le_mul_right _ (Hybrid.branchMono (Hybrid.height_le y))) le_rfl

def multiplyWithCost (I : Index k m) (base : State) (y : Part k m) : State × ℕ :=
  if branchFactor (height y) * cap k m ≤ 2 * (k+m).choose k * width k m ^ 2 then
    let p := paired I base k y
    (⟨base.degree + size y,p.1⟩,p.2)
  else Hybrid.paired I base y

theorem multiplyWithCost_spec (I : Index k m) {base : State} {l : List (Part k m)}
    (ok : Correct base l) (y : Part k m) :
    Correct (multiplyWithCost I base y).1 (y::l) ∧
    (multiplyWithCost I base y).2 ≤ limit k m (height y) := by
  rw [multiplyWithCost,limit]
  split
  next h =>
    rw [paired_eq,min_eq_left h]
    exact ⟨Create.multiply_correct I ok y,charge_le I _ k y (Hybrid.short y)⟩
  next h =>
    rw [Hybrid.paired_eq,min_eq_right (le_of_not_ge h)]
    exact ⟨Hybrid.multiply_correct I ok y,
      (Hybrid.additions_min _ _).trans (min_le_right ..)⟩

def step (I : Index k m) (p : State × ℕ) (y : Part k m) : State × ℕ :=
  let r := multiplyWithCost I p.1 y
  (r.1,p.2 + r.2)

theorem steps_spec (I : Index k m) (p : State × ℕ) {l : List (Part k m)} (ok : Correct p.1 l)
    (ys : List (Part k m)) :
    Correct (ys.foldl (step I) p).1 (ys.reverse ++ l) ∧
    (ys.foldl (step I) p).2 ≤ p.2 + ys.length * budget k m := by
  induction ys generalizing p l with
  | nil => simpa using ok
  | cons y ys ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    obtain ⟨good,charge⟩ := multiplyWithCost_spec I ok y
    obtain ⟨correct,bill⟩ := ih (step I p y) good
    refine ⟨correct,bill.trans ?_⟩
    rw [step,Nat.succ_mul]
    dsimp only
    have := charge.trans (limit_le y)
    omega

def degreeWithCost (l : List (Part k m)) : ℕ × ℕ :=
  match arrange l with
  | [] => (if k*m = 0 then 1 else 0,0)
  | [x] => (atPart (seed (emptyPart k m)).data (dual x),0)
  | [x,y] => (atPart (seed y).data (dual x),0)
  | x :: y :: z :: zs =>
    let p := (z :: zs).foldl (step (index k m)) (seed y,0)
    (atPart p.1.data (dual x),p.2)

theorem degreeWithCost_spec (l : List (Part k m)) :
    (degreeWithCost l).1 = top l ∧
    (degreeWithCost l).2 ≤ (l.length - 2) * budget k m := by
  have eq := Hybrid.degree_correct l
  rw [Hybrid.degree] at eq
  rw [degreeWithCost]
  match e : arrange l with
  | [] =>
    rw [e] at eq
    exact ⟨eq,Nat.zero_le _⟩
  | [x] =>
    rw [e] at eq
    exact ⟨eq,Nat.zero_le _⟩
  | [x,y] =>
    rw [e] at eq
    exact ⟨eq,Nat.zero_le _⟩
  | x :: y :: z :: zs =>
    obtain ⟨ok,bill⟩ := steps_spec (index k m) (seed y,0)
      (seed_correct (Slice.factor k m) y) (z::zs)
    have len := (arrange_perm l).length_eq
    rw [e,List.length_cons,List.length_cons] at len
    refine ⟨?_,?_⟩
    · have good : Correct ((z::zs).foldl (step (index k m)) (seed y,0)).1 (y::z::zs) :=
        ok.perm (List.reverse_cons (a := y) (as := z :: zs) ▸ List.reverse_perm _)
      have perm := arrange_perm l
      rw [e] at perm
      dsimp only
      rw [good.2,product,dual_dual,top_perm perm]
    dsimp only at bill ⊢
    rw [zero_add] at bill
    rw [show l.length - 2 = (z :: zs).length by omega]
    exact bill

def supportRowWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  let zs := bucket I.layers (size x + size y)
  if Row y then (zs.filter fun z => across x z,0)
  else
    let p := multiplyWithCost I (seed x) y
    (zs.filter fun z => 0 < atPart p.1.data z,p.2)

theorem supportRowWithCost_spec (I : Index k m) (x y : Part k m) :
    (supportRowWithCost I x y).1 = supportRow I x y ∧
    (supportRowWithCost I x y).2 ≤ budget k m := by
  rw [supportRowWithCost, supportRow]
  dsimp only
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  have good := seed_correct (Slice.factor k m) x
  obtain ⟨ok,bill⟩ := multiplyWithCost_spec I good y
  refine ⟨?_,bill.trans (limit_le y)⟩
  simp only [ok.2,(Hybrid.indexed_correct I good y).2]

def transitionWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  match immediate x y with
  | some zs => (zs,0)
  | none =>
    if level y - size y ≤ level x - size x then supportRowWithCost I x y
    else supportRowWithCost I y x

theorem transitionWithCost_spec (I : Index k m) (x y : Part k m) :
    (transitionWithCost I x y).1 = transition x y ∧
    (transitionWithCost I x y).2 ≤ budget k m := by
  rw [← transitionAt_eq I,transitionAt,transitionWithCost]
  cases immediate x y with
  | some => exact ⟨rfl,Nat.zero_le _⟩
  | none =>
    simp only [oriented]
    split <;> exact supportRowWithCost_spec _ _ _

end ThreePlane.Compute.LR.Product.Dyadic
