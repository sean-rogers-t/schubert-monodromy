module

public import ThreeGlobal.ExchangeComplexityScoreRun
public import ThreeGlobal.ExchangeComplexityStripEnvelope

/-!
# Sparse strips in the rank search

Run the search retaining a single witness per shape pair. All binary
supports and initial and auxiliary degrees now use the adaptive strip
plan. The binary support lists agree in order, so the specific retained
witnesses, reduced ranks and early exits agree as well.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Score.Dyadic

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι : Type} {n k m s t d : ℕ}

section Search

open DP Joint.Fast

/-- Avoid forcing the index for a direct support test. -/
@[noinline] def step (I : Thunk (Product.Index k m)) : Trans k m := fun x y =>
  match Product.immediate x y with
  | some zs => zs
  | none =>
    if Product.level y - Product.size y ≤ Product.level x - Product.size x then
      (Product.Dyadic.supportRowWithCost I.get x y).1
    else (Product.Dyadic.supportRowWithCost I.get y x).1

theorem step_pair (I : Thunk (Product.Index k m)) (x y : Product.Part k m) :
    Product.Dyadic.transitionWithCost I.get x y =
      (step I x y, Product.Dyadic.transitionAdditions x y) := by
  refine Prod.ext ?_ ?_
  · rw [step,Product.Dyadic.transitionWithCost]
    cases Product.immediate x y with
    | some => rfl
    | none => dsimp only; split <;> rfl
  rw [Product.Dyadic.transitionAt_charge]

theorem step_eq (I : Thunk (Product.Index k m)) : step I = Product.transition := by
  funext x y
  have eq := (Product.Dyadic.transitionWithCost_spec I.get x y).1
  rw [step_pair] at eq
  exact eq

variable [DecidableEq ι]

def best (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  let first := Thunk.mk fun _ => Product.index k m
  let second := Thunk.mk fun _ => Product.index s t
  let v := l.foldr (fun i states =>
    compact code objective ((menu i).flatMap fun a =>
      states.flatMap (Fast.cross (step first) (step second) i (Fast.item a)))) [initial ι n k m s t]
  (v.filter (fun z => z.score = d)).argmax State.value

theorem best_eq (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :
    best menu l d = Score.best menu l d := by
  simp only [best,Score.best,step_eq,Fast.step_eq]

def select (T : DP.Task ι n) (e : Fin d ≃ ι) (c : ℤ) : Option (VectorZ ι n) :=
  if T.first.center c ∧ T.second.center c then
    (best (T.offered c) (DP.labels e) (T.total c)).map (T.emit c)
  else none

@[noinline] def seek (T : DP.Task ι n) (e : Fin d ≃ ι) (b : Band) : Option (VectorZ ι n) :=
  trial T.high b fun x => if b.1 ≤ x ∧ x ≤ b.2 then select T e x else none

theorem seek_eq (T : DP.Task ι n) (e : Fin d ≃ ι) (b : Band) :
    seek T e b = Score.seek T e b := by
  simp only [seek,select,best_eq,Score.seek,Score.select]

variable [Fintype ι]

@[noinline] def base (e : Fin d ≃ ι) (r : VectorZ ι n) : Fast.Buffer ι n :=
  Fast.memo e ((seek (meetings r) e (meetMin r none,r none - 2)).getD 0)

@[noinline] def low (e : Fin d ≃ ι) (r c : VectorZ ι n) : Fast.Buffer ι n :=
  if euler r c = 0 then ⟨r,r none⟩
  else Fast.memo e ((seek (downward r c) e (0,r none)).getD 0)

@[noinline] def high (e : Fin d ≃ ι) (r w : VectorZ ι n) : Fast.Buffer ι n :=
  if euler w (dims ι n-r) = 0 then ⟨r,r none⟩
  else Fast.memo e ((seek (upward r w) e (r none,min (dims ι n none) (2*r none))).getD 0)

omit [Fintype ι] in
theorem base_eq (e : Fin d ≃ ι) (r : VectorZ ι n) : base e r = Score.base e r := by
  simp only [base,Score.base,seek_eq]

theorem low_eq (e : Fin d ≃ ι) (r c : VectorZ ι n) : low e r c = Score.low e r c := by
  simp only [low,Score.low,seek_eq]

theorem high_eq (e : Fin d ≃ ι) (r w : VectorZ ι n) : high e r w = Score.high e r w := by
  simp only [high,Score.high,seek_eq]

end Search

def degree (xs : List (Product.Part k m)) := (Product.Dyadic.degreeWithCost xs).1

theorem degree_eq (xs : List (Product.Part k m)) :
    degree xs = Product.Hybrid.degree xs :=
  congrArg Prod.fst (Product.Dyadic.degreeWithCost_eq xs)

variable [Fintype ι]

section Count

open Saturate
attribute [local instance] Fast.admissibleDec Fast.shapeDec

def countShape (e : Fin d ≃ ι) (r : VectorZ ι n) (p : ι → Fin k → ℕ) : ℕ :=
  if s : Shape p n (n-k) then
    if Admissible r (ranks (heights s) k) then
      degree (Product.ofShape s e)
    else 0
  else 0

def count (e : Fin d ≃ ι) (r : VectorZ ι n) : ℕ :=
  let p := Fast.table e (ordinary r)
  countShape e r p.atLabel

theorem count_eq (e : Fin d ≃ ι) (r : VectorZ ι n) :
    count e r = Fast.count e r := by
  simp only [count,countShape,Fast.count,Fast.countShape,degree_eq]

def jump (e : Fin d ≃ ι) (r β : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  if β none = 0 then (r,D / count e r,1)
  else nextRank r β D 0 (count e (Fast.memo e (r-β)).get) (count e (Fast.memo e (r+β)).get)

theorem jump_eq (e : Fin d ≃ ι) (r β : VectorZ ι n) (D : ℕ) :
    jump e r β D = Fast.jump e r β D := by
  simp only [jump,count_eq,Fast.jump]

end Count

variable [DecidableEq ι]

def reduce (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  let h := Fast.memo e r
  let a := base e h.get
  let c := Fast.memo e (dims ι n - (h.get+h.get-a.get))
  let α := low e h.get c.get
  let w := Fast.memo e (a.get+α.get)
  let R := high e h.get w.get
  let y := R.get - h.get
  let l := Fast.memo e (α.get+y)
  let b := Fast.memo e (α.get-a.get-y)
  jump e l.get b.get D

theorem reduce_eq (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    reduce e r D = Score.reduce e r D := by
  simp only [reduce,Score.reduce,base_eq,low_eq,high_eq,jump_eq]

def run (e : Fin d ≃ ι) :
    ℕ → VectorZ ι n → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [(D,1)] else
      let a := reduce e (Saturate.close (Fast.memo e r).get) D
      let N := a.2.1
      let j := a.2.2
      restore N j (run e fuel a.1 (D*j / (N-j+1)))

theorem run_eq (e : Fin d ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (D : ℕ) :
    run e fuel r D = Score.run e fuel r D := by
  induction fuel generalizing r D with
  | zero => rfl
  | succ fuel ih =>
    rw [run,Score.run]
    simp only [reduce_eq,ih]

open ThreePlane.Duality Wreath
variable [Encodable ι] {a : ι → Fin k → ℕ}

def outcome (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ) : Answer :=
  if D ≤ 65536 ∧ Certificate.early k m (Fintype.card ι) D = true then Pieri.single D
  else answer (if D = 0 then none else
    some (run e (depth k m (Fintype.card ι)) (ranks (heights s) k) D))

def solve (s : Shape a n m) (e : Fin d ≃ ι) : Answer :=
  outcome s e (degree (Product.ofShape s e))

theorem solve_eq (s : Shape a n m) (e : Fin d ≃ ι) :
    solve s e = answer (Compute.compute s) := by
  rw [← Score.solve_eq s e]
  simp only [solve,Score.solve,outcome,Score.outcome,run_eq,degree_eq]

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some err => .invalid err
  | none => solve ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions k m l = Compute.classify k m l := by
  unfold fromPartitions Compute.classify
  split <;> split <;> first | exact solve_eq (ι := Fin l.length) _ _ | grind

end ThreePlane.Compute.LR.Score.Dyadic
