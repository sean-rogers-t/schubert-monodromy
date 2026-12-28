module

public import ThreeGlobal.ExchangeLRAnswer

/-!
# Keep the fallback calls in the LR dispatcher

An unsuccessful four-rectangle removal can lead to two calculations.
The smaller call has already run when the fallback starts. Record
both, in execution order. Dimensional simplifications, opposite-flag
tests and recognizers do not themselves invoke this LR evaluator.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Trace

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

structure Job where
  k : ℕ
  m : ℕ
  l : Partitions

abbrev Report := Answer × List Job

def record (k m : ℕ) (l : Partitions) : Report := (terminal k m l,[⟨k,m,l⟩])

def simplify : ℕ → ℕ → ℕ → Partitions → Report
  | 0, k, m, l => record k m l
  | n+1, k, m, l =>
    match Simplify.step k m l with
    | .stop => record k m l
    | .empty => (.zero,[])
    | .next u v t => simplify n u v t

theorem simplify_eq (n k m : ℕ) (l : Partitions) :
    (simplify n k m l).1 = Simplify.loop Simplify.step terminal n k m l := by
  induction n generalizing k m l with
  | zero => rfl
  | succ n ih =>
    rw [simplify,Simplify.loop]
    cases Simplify.step k m l <;> first | rfl | exact ih ..

def fallback (n k m : ℕ) (l : Partitions) : Report :=
  match validate k m l with
  | some err => (.invalid err,[])
  | none => simplify n k m l

theorem fallback_eq (n k m : ℕ) (l : Partitions) :
    (fallback n k m l).1 = Simplify.run Simplify.step terminal n k m l := by
  rw [fallback,Simplify.run]
  cases validate k m l
  · exact simplify_eq ..
  rfl

/-- Keep the inner trace on failure, including a smaller empty answer. -/
def wrap (n : ℕ) : ℕ → ℕ → ℕ → Partitions → Report
  | 0, k, m, l => fallback n k m l
  | fuel+1, k, m, l =>
    if (k = 0 ∨ m = 0) ∧ validate k m l = none then (.positive 1 [],[])
    else match peel k m l with
      | none => fallback n k m l
      | some p =>
        let a := wrap n fuel p.rows p.cols p.rest
        match a.1 with
        | .positive d xs =>
          (.positive (d*(p.j+p.w).choose (min p.j p.w)) (xs ++ [(p.j+p.w,min p.j p.w)]),a.2)
        | _ =>
          let b := fallback n k m l
          (b.1,a.2 ++ b.2)

theorem wrap_eq (n fuel k m : ℕ) (l : Partitions) :
    (wrap n fuel k m l).1 =
      accelerate (Simplify.run Simplify.step terminal n) fuel k m l := by
  induction fuel generalizing k m l with
  | zero => exact fallback_eq ..
  | succ fuel ih =>
    rw [wrap,accelerate]
    split
    · rfl
    cases peel k m l with
    | none => exact fallback_eq ..
    | some p =>
      dsimp only
      rw [← ih]
      cases (wrap n fuel p.rows p.cols p.rest).1 <;> first | rfl | exact fallback_eq ..

def main (k m : ℕ) (l : Partitions) : Report :=
  match small k m l with
  | some ans => (ans,[⟨k,m,l⟩])
  | none =>
    let n := k+m+1
    let t := l.map trim
    match Simplify.probe n k m t with
    | some ans => (ans,[])
    | none => wrap n n k m t

theorem main_eq (k m : ℕ) (l : Partitions) :
    (main k m l).1 = algorithm k m l := by
  rw [main,algorithm]
  cases small k m l with
  | some => rfl
  | none =>
    dsimp only
    rw [Simplify.accelerate]
    cases Simplify.probe (k+m+1) k m (l.map trim)
    · exact wrap_eq ..
    rfl

end ThreePlane.Compute.LR.Trace
