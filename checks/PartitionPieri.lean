import ThreeGlobal.ExchangePieriGeometry

namespace PartitionPieri

open ThreePlane ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Duality ThreePlane.Exchange.Wreath

#eval pieriProbe 1 14 [[2],[3],[4],[1],[],[3],[1]]
#eval pieriProbe 8 1 [[1,1],[1,1,1],[],[1],[1],[1]]
#eval pieriProbe 2 6 [[5,1],[2,1],[1,1],[1]]
#eval oppositeProbe 2 6 [[5,1],[2,1],[1,1],[1]]
#eval pieriProbe 2 6 [[4,1],[2,1],[2,1],[1]]
#eval pieriProbe 2 6 [[3,1],[3,1],[2],[1,1]]
#eval pieriProbe 2 8 [[4,2],[3,1],[2],[2],[1,1]]
#eval pieriProbe 6 2 [[2,1,1,1,1],[2,1],[2],[1]]
#eval pieriProbe 2 5 [[3,3],[2,2]]
#eval pieriProbe 2 7 [[4,4],[2,2],[1,1]]
#eval pieriProbe 1 5 [[1],[2],[1]]
#eval pieriProbe 2 2 [[1],[1],[1],[1]]

set_option maxHeartbeats 700000
example : classify 1 14 [[2],[3],[4],[1],[],[3],[1]] = .positive 1 [] :=
  pieriProbe_sound (by decide)
example : classify 8 1 [[1,1],[1,1,1],[],[1],[1],[1]] = .positive 1 [] :=
  pieriProbe_sound (by decide)
example : classify 2 6 [[5,1],[2,1],[1,1],[1]] = .zero := pieriProbe_sound (by decide)
example : oppositeProbe 2 6 [[5,1],[2,1],[1,1],[1]] = none := by decide
example : classify 2 6 [[4,1],[2,1],[2,1],[1]] = .positive 1 [] := pieriProbe_sound (by decide)
example : classify 2 6 [[3,1],[3,1],[2],[1,1]] = .positive 1 [] := pieriProbe_sound (by decide)
example : classify 6 2 [[2,1,1,1,1],[2,1],[2],[1]] = .zero := pieriProbe_sound (by decide)
example : classify 2 7 [[4,4],[2,2],[1,1]] = .positive 1 [] := pieriProbe_sound (by decide)
example : ∃ d, 1 < d ∧ classify 2 8 [[4,2],[3,1],[2],[2],[1,1]] = .positive d [(d,1)] := by
  have v : ValidInput 2 8 [[4,2],[3,1],[2],[2],[1,1]] := by
    rw [← validate_iff_validInput]
    decide
  apply (two_rows v).2.2.mpr
  decide

theorem strict_geometric (K ι : Type) [Field K] [CharZero K] [Fintype ι]
    {m : ℕ} {a : ι → Fin 2 → ℕ} (s : Shape a (m+2) m)
    (h : 4 ≤ (Finset.univ.filter (fun i => a i 1 < a i 0)).card)
    (h' : ∀ i, a i 0 + ∑ j, a j 1 < m + a i 1) :
    let d := Nat.card ↥(solutions (geometricCell K ι (m+2)) a m)
    1 < d ∧ Tower (geometricAction K (m+2) m a) [(d,1)] ∧
      Tower (incidenceAction K (m+2) m a) [(d,1)] := by
  have many : 1 < genericDegree K (m+2) m a := by
    apply (Pieri.many_iff K s).mpr
    constructor
    · have eq : Pieri.active a = Finset.univ.filter (fun i => a i 1 < a i 0) := by
        ext i
        simp only [Pieri.mem_active,Pieri.weight,Finset.mem_filter,Finset.mem_univ,true_and]
        omega
      rwa [eq]
    intro i
    have := h' i
    have := Pieri.weight_add s i
    have := (Pieri.areas s).1
    omega
  exact ⟨many,Pieri.level s (.inl (by omega)) many⟩

#print axioms strict_geometric
#print axioms Pieri.projective
#print axioms Pieri.maximal
#print axioms Pieri.few_unique
#print axioms Pieri.positive_iff
#print axioms Pieri.one_iff
#print axioms Pieri.many_iff
#print axioms Pieri.Double.Four.many
#print axioms Pieri.Double.Four.joint
#print axioms Pieri.Double.Four.independent
#print axioms Pieri.Double.Four.solved
#print axioms Pieri.Double.many_of_independent
#print axioms pieriProbe_sound
#print axioms pieriProbe_hits
#print axioms pieriProbe_remaining
#print axioms two_rows
#print axioms Pieri.classify_low

end PartitionPieri
