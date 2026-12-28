import checks.LRConsumer
import ThreeGlobal.ExchangeLRAnswer

/-!
# Check the LR solver against the explicit generic flags and incidence lifts

The specification uses actual subspaces, vector transport and equality
of permutation images in both directions. The incidence conditions
are equations by minors over every affine test ring.
-/

noncomputable section
namespace OrdinarySchubert.Partitions.LRFull

open Equiv ThreePlane.Compute
open AlgebraicGeometry CategoryTheory
open ExplicitFlagAudit (BaseProduct Lift IsIncidence actsL)

theorem all_inputs : Correct LR.algorithm Answer.invalid Answer.zero Answer.positive := by
  rw [show LR.algorithm = classify from funext fun k => funext fun m => funext (LR.algorithm_eq k m)]
  exact correct

variable (K : Type) [Field K] [CharZero K] (k m : ℕ) (l : List (List ℕ))
    {xs : List (ℕ × ℕ)}

theorem positive_iff (d : ℕ) (ys : List (ℕ × ℕ)) :
    LR.algorithm k m l = .positive d ys ↔ Fits k m l ∧ 0 < d ∧
      Nat.card (Points K k m l) = d ∧ Indexed (Image K k m l) ys := by
  rw [LR.algorithm_eq]
  exact OrdinarySchubert.Partitions.positive_iff K k m l d ys

theorem incidence (v : Fits k m l) :
    (∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i) ∧
    ∀ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i →
      Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card (Points K k m l) ∧
      (LR.algorithm k m l = .zero ↔ IsEmpty (Lift i)) ∧
      (∀ d xs, LR.algorithm k m l = .positive d xs ↔ 0 < d ∧ Nat.card (Lift i) = d ∧
        Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) xs) := by

  simp only [LR.algorithm_eq]
  exact OrdinarySchubert.Partitions.incidence K k m l v

theorem incidence_unique {d : ℕ}
    (h : LR.algorithm k m l = .positive d xs)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m)
    (hi : IsIncidence (padded k l) i) (ys : List (ℕ × ℕ)) :
    Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) ys ↔ ys = xs := by

  rw [LR.algorithm_eq] at h
  exact OrdinarySchubert.Partitions.incidence_unique K k m l h i hi ys

theorem rows (v : Fits 2 m l) :
    Finite (Points K 2 m l) ∧ Nat.card (Points K 2 m l) =
      LR.Plan.solve (l.map fun u => u[0]?.getD 0 - u[1]?.getD 0) ∧
      ∀ p, Image K 2 m l p := by
  rw [LR.Plan.solve_eq,← LR.fastCount_eq]
  exact LRCheck.rows K v

theorem columns (v : Fits k 2 l) :
    Finite (Points K k 2 l) ∧ Nat.card (Points K k 2 l) =
      LR.Plan.solve (l.map fun u => u.count 1) ∧
      ∀ p, Image K k 2 l p := by
  rw [LR.Plan.solve_eq,← LR.fastCount_eq]
  exact LRCheck.columns K v

#print axioms all_inputs
#print axioms positive_iff
#print axioms incidence
#print axioms incidence_unique
#print axioms rows
#print axioms columns
#print axioms LR.algorithm_degree
#print axioms LR.Fast.fromPartitions_eq
#print axioms LR.DP.fromPartitions_eq

end OrdinarySchubert.Partitions.LRFull
