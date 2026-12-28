import ThreeGlobal.ExchangeOpposite

open ThreePlane.Compute

#eval classifyOpposite 2 2 [[2],[1,1]]
#eval classifyOpposite 2 3 [[3],[1,1],[1]]
#eval classifyOpposite 2 2 [[1,1],[1,1]]
#eval classifyOpposite 2 2 [[2,1],[],[1],[0,0]]
#eval classifyOpposite 2 2 [[2,2]]
#eval classifyOpposite 0 0 []
#eval classifyOpposite 0 1 [[],[]]
#eval classifyOpposite 3 0 [[0,0],[]]
#eval classifyOpposite 2 2 [[1,2],[1]]
#eval oppositeProbe 2 2 [[1],[1],[1],[1]]
example : oppositeProbe 2 2 [[2],[1,1]] = some .zero := by decide
example : oppositeProbe 2 2 [[1,1],[1,1]] = some (.positive 1 []) := by decide
example : oppositeProbe 2 3 [[3],[1,1],[1]] = some .zero := by decide
example : oppositeProbe 2 2 [[1],[1],[1],[1]] = none := by decide
example : classify 2 2 [[2,1],[],[1],[0,0]] = .positive 1 [] := oppositeProbe_sound (by decide)
example : classify 2 2 [[2,2]] = .positive 1 [] := oppositeProbe_sound (by decide)
example : classify 0 1 [[],[]] = .positive 1 [] := oppositeProbe_sound (by decide)
example : classify 3 0 [[0,0],[]] = .positive 1 [] := oppositeProbe_sound (by decide)
#print axioms ThreePlane.Compute.Opposite.generic_disjoint
#print axioms ThreePlane.Compute.Opposite.complementary
#print axioms ThreePlane.Compute.Opposite.small
#print axioms ThreePlane.Compute.oppositeProbe_sound
#print axioms ThreePlane.Compute.oppositeProbe_none_iff
#print axioms ThreePlane.Compute.classifyOpposite_eq

#eval classifyOpposite 7 9 [[9,8,7,6,5,4,1],[8,5,4,3,2,1]]
#eval classifyOpposite 7 9 [[9,8,7,6,5,4,1],[8,5,4,3,2,1,1]]
#eval classifyOpposite 7 9 [[9,8,7,6,5,4,1],[6,5,4,3,2,1,1],[1]]
#print axioms ThreePlane.Compute.oppositeProbe_complementary
#print axioms ThreePlane.Compute.oppositeProbe_zero

open ThreePlane ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Duality
theorem opposite_lift (K : Type) [Field K] [CharZero K] (k m : ℕ)
    (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    classifyOpposite k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [classifyOpposite_eq,classify_positive K]

theorem complementary_labeled (K : Type) [Field K] [CharZero K] {k m : ℕ}
    {l : List (List ℕ)} (v : ValidInput k m l) {i j : Fin l.length} (hij : i ≠ j)
    (h : ∀ r, rows k l i r + rows k l j r.rev = m) :
    genericDegree K (k+m) m (rows k l) = 1 ∧
      Tower (geometricAction K (k+m) m (rows k l)) [] ∧
      Tower (incidenceAction K (k+m) m (rows k l)) [] :=
  ((classify_positive K ..).mp (oppositeProbe_sound (oppositeProbe_complementary v hij h))).2.2

#print axioms opposite_lift
#print axioms complementary_labeled
