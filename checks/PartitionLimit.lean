import ThreeGlobal.ExchangeDegreeMonodromy
import checks.PartitionConsumer

/-! Check raw local classifiers against the flag-coordinate specification. -/

namespace PartitionLimit
open ThreePlane ThreePlane.Compute ThreePlane.Compute.LocalTests
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local
open OrdinarySchubert.Partitions

theorem byDegreeWindow_correct : Correct byDegreeWindow Answer.invalid Answer.zero Answer.positive := by
  rw [show byDegreeWindow = Compute.classify from
    funext fun k => funext fun m => funext (byDegreeWindow_eq k m)]
  exact correct

theorem least_ambiguous_degree (L : ℕ) (h : 2 ≤ L) :
    IsLeast {d : ℕ | 1 ≤ d ∧ AtDegree d L} (L * (L+1)) := by
  have pos : 1 ≤ L*(L+1) := Nat.mul_pos (by omega) (by omega)
  exact ⟨⟨pos,(atDegree_iff_limit pos).mpr (by rw [consecutive_limit h]; omega)⟩,
    fun _ m => atDegree_lower m.1 h m.2⟩

theorem prime_or_square (d : ℕ) (pos : 1 ≤ d) :
    degreeLimit d ≤ 2 ↔ d = 1 ∨ d.Prime ∨ ∃ p : ℕ, p.Prime ∧ d = p*p := by
  rw [← not_lt,degreeLimit_large pos le_rfl,no_strict_factor_iff pos]

#guard withDegree 4 2 (rows 2 [[2],[1,1]]) 0 == .zero
#guard withDegree 2 1 (rows 1 [[1]]) 1 == .positive 1 []
#guard withDegree 5 3 (rows 2 [[1],[1],[1],[1],[1],[1]]) 5 == .positive 5 [(5,1)]
#guard byDegreeWindow 2 2 [[1]] == .invalid (.area 1 4)
#guard [1,2,3,4,5,6,8,9,10,12,16,25,36,48,64].map degreeLimit ==
  [0,0,0,2,0,3,3,2,3,4,3,2,5,7,5]
#guard decodeView 49 2 [(2,0)] == [(7,1),(7,1)]
#guard decodeView 49 2 [(1,0)] == [(49,1)]
#guard decodeView 12 4 [(3,1),(4,1)] == [(3,1),(4,1)]
#guard decodeView 49 3 [(3,1),(3,1)] == [(7,1),(7,1)]
#guard decodeView 42 7 [(6,1),(7,1)] == [(6,1),(7,1)]
#guard decodeView 70 8 [(8,4)] == [(8,4)]

#print axioms byDegreeWindow_correct
#print axioms least_ambiguous_degree
#print axioms prime_or_square
#print axioms numeric_unique
#print axioms sharp_examples
#print axioms repair_eq
#print axioms tower_prime_power_iff
#print axioms uniform_bound

end PartitionLimit
