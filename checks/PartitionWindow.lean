import ThreeGlobal.ExchangeLocalMonodromy
import checks.PartitionConsumer

/-! Check raw local classifiers against the flag-coordinate specification. -/

namespace PartitionWindow
open ThreePlane ThreePlane.Compute ThreePlane.Compute.LocalTests
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local
open OrdinarySchubert.Partitions

def starAnswer (k m : ℕ) (l : List (List ℕ)) := (Compute.Star.byStars k m l).1

theorem byWindow_correct : Correct byWindow Answer.invalid Answer.zero Answer.positive := by
  rw [show byWindow = Compute.classify from
    funext fun k => funext fun m => funext (byWindow_eq k m)]
  exact correct

theorem byCliques_correct : Correct byCliques Answer.invalid Answer.zero Answer.positive := by
  rw [show byCliques = Compute.classify from
    funext fun k => funext fun m => funext (byCliques_eq k m)]
  exact correct

theorem starAnswer_correct : Correct starAnswer Answer.invalid Answer.zero Answer.positive := by
  rw [show starAnswer = Compute.classify from
    funext fun k => funext fun m => funext (Compute.Star.byStars_eq k m)]
  exact correct

#guard byWindow 0 0 [] == .positive 1 []
#guard withLimit 0 3 [[],[]] == (.positive 1 [],2)
#guard withLimit 1 2 [[0,2]] == (.invalid (.height 0 2 1),0)
#guard byCliques 0 0 [] == .positive 1 []
#guard starAnswer 0 0 [] == .positive 1 []
#guard byPartitions 4 10 (eight 2 3) == .positive 12 [(3,1),(4,1)]
#guard byPartitions 4 10 (eight 3 2) == .positive 12 [(4,1),(3,1)]
#guard towerOrder [(3,1),(4,1)] == 31104
#guard towerOrder [(4,1),(3,1)] == 82944
#guard neededArity [(3,1),(4,1)] == 5
#guard neededArity [(4,2)] == 3
#guard neededArity [(5,2),(9,2)] == 5

theorem budget (n : ℕ) (hn : 2 ≤ n) :
    (withLimit 4 (4*n-2) (eight (n-1) n)).2 = n+2 := by
  rw [withLimit_eq,(eight_pair hn).1]
  simp only [limit,forwardLevels,neededArity,Nat.div_one]
  omega

#print axioms byWindow_correct
#print axioms byCliques_correct
#print axioms starAnswer_correct
#print axioms budget
#print axioms geometric_alternative_iff
#print axioms eight_contrast

end PartitionWindow
