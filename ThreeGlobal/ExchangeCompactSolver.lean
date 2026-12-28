module

public import ThreeGlobal.ExchangeCompactRoots

/-! A total algorithm with the same specification as the signed
root-set counter, now using compact polynomial arithmetic. -/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Code QF Separate ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Place ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {T σ : Type} [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]

def compact (p : QF T σ) : Option ℕ :=
  Compact.result (Compact.read Code.Normal.norm line (eliminate genericLinear (enlarge p)))

theorem compact_eq (p : QF T σ) : compact p = cardinality p :=
  Compact.agrees Code.Normal.read_norm _ _

variable {ι : Type} [Fintype ι] [Encodable ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

def compactBin (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : Option ℕ :=
  compact (ThreePlane.Compute.Normal.pairModel n m a b)

def byCompact (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => answer (decodePairs k fun b => (compactBin (k+m) m (rows k l) b).getD 0)

theorem byCompact_eq (k m : ℕ) (l : List (List ℕ)) :
    byCompact k m l = classify k m l := by
  rw [← byRootSets_eq]
  simp only [byCompact,byRootSets,rootAnswer,rootBin,compactBin,compact_eq]
  rfl

end ThreePlane.Compute.Scalar
