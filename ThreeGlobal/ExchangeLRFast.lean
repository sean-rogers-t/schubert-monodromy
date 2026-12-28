module

public import ThreeGlobal.ExchangeLRFastRun
public import ThreeGlobal.ExchangeLRProductCertificate

/-! An exact partition algorithm using the two-support dynamic program in all nontrivial ranks. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality Wreath
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {a : ι → Fin k → ℕ} {d : ℕ}

def outcome (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ) : Answer :=
  if D ≤ 65536 ∧ Certificate.early k m (Fintype.card ι) D = true then Pieri.single D
  else answer (if D = 0 then none else
    some (run e (depth k m (Fintype.card ι)) (ranks (heights s) k) D))

theorem outcome_eq (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ)
    (h : D = genericDegree ℚ n m a) : outcome s e D = answer (compute s) := by
  rw [outcome]
  split
  next small => exact (Certificate.early_sound s h.symm small.2).symm
  rw [run_eq]
  exact congrArg answer (Repeat.levels_eq (DP.limited_correct e) s e D h)

def solve (s : Shape a n m) (e : Fin d ≃ ι) : Answer :=
  outcome s e (Product.Hybrid.degree (Product.ofShape s e))

theorem solve_eq (s : Shape a n m) (e : Fin d ≃ ι) :
    solve s e = answer (compute s) :=
  outcome_eq s e _ ((Product.Hybrid.degree_eq _).trans (Product.generic_degree ℚ s e).symm)

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some err => .invalid err
  | none => solve ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions k m l = Compute.classify k m l := by
  unfold fromPartitions Compute.classify
  split <;> split <;> first | exact solve_eq (ι := Fin l.length) _ _ | grind

end ThreePlane.Compute.LR.Fast
