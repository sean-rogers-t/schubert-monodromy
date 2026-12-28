module

public import ThreeGlobal.ExchangeLRFastCount

/-! Cached geometric reduction with exact comparison to the verified rank recursion. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable [Fintype ι] [DecidableEq ι] {t : ℕ}

def jump (e : Fin t ≃ ι) (r β : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  if β none = 0 then (r,D / count e r,1)
  else nextRank r β D 0 (count e (memo e (r-β)).get) (count e (memo e (r+β)).get)

def reduce (e : Fin t ≃ ι) (r : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  let h := memo e r
  let a := base e h.get
  let c := memo e (dims ι n - (h.get+h.get-a.get))
  let α := low e h.get c.get
  let w := memo e (a.get+α.get)
  let R := high e h.get w.get
  let y := R.get - h.get
  let l := memo e (α.get+y)
  let b := memo e (α.get-a.get-y)
  jump e l.get b.get D

theorem reduce_eq (e : Fin t ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    reduce e r D = Engine.reduce (DP.limited e n) e r D := by
  simp only [reduce,jump,base_eq,low_eq,high_eq,memo_get,count_eq,
    Engine.reduce,DP.limited,Engine.jump]
  rfl

def run (e : Fin t ≃ ι) :
    ℕ → VectorZ ι n → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [(D,1)] else
      let a := reduce e (Saturate.close (memo e r).get) D
      let N := a.2.1
      let j := a.2.2
      restore N j (run e fuel a.1 (D*j / (N-j+1)))

theorem run_eq (e : Fin t ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (d : ℕ) :
    run e fuel r d = Repeat.run (DP.limited e n) e fuel r d := by
  induction fuel generalizing r d with
  | zero => rfl
  | succ u ih =>
    rw [run,Repeat.run]
    simp only [memo_get,reduce_eq,ih]

end ThreePlane.Compute.LR.Fast
