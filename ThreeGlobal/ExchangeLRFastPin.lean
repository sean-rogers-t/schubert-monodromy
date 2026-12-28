module

public import ThreeGlobal.ExchangeLRFastIndex
public import ThreeGlobal.ExchangeLRDPCap

/-! Evaluate each rank search once, keeping an array of the returned entries. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP Joint.Fast
variable {d : ℕ}

structure Buffer (ι : Type) (n : ℕ) where
  get : VectorZ ι n
  center : ℤ

/-- Force the values of a recursive rank once, before it is used in the next search. -/
@[noinline] def memo (e : Fin d ≃ ι) (r : VectorZ ι n) : Buffer ι n :=
  let a := Array.ofFn (fun j => Array.ofFn (fun t => r (some (e j,t))))
  let c := r none
  ⟨fun v => match v with
  | none => c
  | some (i,t) =>
    let u := a[(e.symm i).val]'(by simp only [a,Array.size_ofFn]; exact Fin.isLt _)
    u[t.val]'(by simp only [u,a,Array.getElem_ofFn,Array.size_ofFn]; exact Fin.isLt _), c⟩

theorem memo_get (e : Fin d ≃ ι) (r : VectorZ ι n) : (memo e r).get = r :=
  cache_eq e r

variable [Fintype ι] [DecidableEq ι]

/-- Keep a tag on the optional result. Partial application of a function-valued
search can rerun the entire search at every read of a vertex. -/
@[noinline] def seekDP (e : Fin d ≃ ι) (T : Task ι n) (b : Band) : Option (VectorZ ι n) :=
  trial T.high b fun x => if b.1 ≤ x ∧ x ≤ b.2 then select T e x else none

omit [Fintype ι] in
theorem seek_eq (e : Fin d ≃ ι) (T : Task ι n) (b : Band) :
    (seekDP e T b).getD 0 = T.find e b := by
  simp only [seekDP,select_eq]; rfl

@[noinline] def base (e : Fin d ≃ ι) (r : VectorZ ι n) : Buffer ι n :=
  memo e ((seekDP e (meetings r) (meetMin r none,r none - 2)).getD 0)

@[noinline] def low (e : Fin d ≃ ι) (r c : VectorZ ι n) : Buffer ι n :=
  if euler r c = 0 then ⟨r,r none⟩
  else memo e ((seekDP e (downward r c) (0,r none)).getD 0)

@[noinline] def high (e : Fin d ≃ ι) (r w : VectorZ ι n) : Buffer ι n :=
  if euler w (dims ι n-r) = 0 then ⟨r,r none⟩
  else memo e ((seekDP e (upward r w) (r none,min (dims ι n none) (2*r none))).getD 0)

omit [Fintype ι] in
theorem base_eq (e : Fin d ≃ ι) (r : VectorZ ι n) : (base e r).get = DP.meeting e r := by
  rw [base,memo_get,seek_eq]; rfl

theorem low_eq (e : Fin d ≃ ι) (r c : VectorZ ι n) : (low e r c).get = DP.low e r c := by
  simp [low,DP.low,memo_get,seek_eq,apply_ite Buffer.get]

theorem high_eq (e : Fin d ≃ ι) (r w : VectorZ ι n) : (high e r w).get = DP.capped e r w := by
  simp [high,DP.capped,memo_get,seek_eq,apply_ite Buffer.get]

end ThreePlane.Compute.LR.Fast
