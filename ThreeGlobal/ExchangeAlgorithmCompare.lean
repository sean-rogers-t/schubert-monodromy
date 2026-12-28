module

public import ThreeGlobal.ExchangeAlgorithmPartitions
public import ThreeGlobal.ExchangeClassifier

/-!
# The two computations agree on every valid shape

The computations share the decision procedure for polynomial systems.
The reduction on the fixed star does not use the rank histogram or
its decoder. Equality follows from the actual permutation actions.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm

open ThreePlane.Frame ThreePlane.Compute

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {k m n : ℕ}
    {a : ι → Fin k → ℕ}

theorem agree (s : Shape a n m) :
    (fromShape s).1 = count s 0 ∧ tower s = compute s := by
  refine ⟨(packet_degree ℚ s).trans (count_degree ℚ s).symm,?_⟩
  cases e : compute s with
  | none => exact (tower_none ℚ s).mpr ((compute_eq_none ℚ s).mp e)
  | some xs => exact (tower_geometric ℚ s xs).mpr ((compute_eq_some ℚ s xs).mp e).1

theorem tower_point (s : Shape a n m) : tower s = some [] ↔ (fromShape s).1 = 1 := by
  rw [(agree s).2,compute_eq_nil ℚ s,packet_degree ℚ s]

/-- Raw-input version of the deterministic packet recursion. -/
def byPackets (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => answer (tower (((validate_eq_none_iff k m l).mp h).2))

theorem byPackets_eq (k m : ℕ) (l : List (List ℕ)) :
    byPackets k m l = ThreePlane.Compute.classify k m l := by
  unfold byPackets ThreePlane.Compute.classify
  split <;> split
  · congr 1; exact Option.some.inj (by grind)
  · grind
  · grind
  next h _ => rw [(agree (((validate_eq_none_iff k m l).mp h).2)).2]

end ThreePlane.Exchange.Algorithm
