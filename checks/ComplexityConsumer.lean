import checks.LRConsumer
import ThreeGlobal.ExchangeComplexity

/-!
# Check the LR solver against the explicit generic flags and incidence lifts

The specification uses actual subspaces, vector transport and equality
of permutation images in both directions. The incidence conditions
are equations by minors over every affine test ring.
-/

noncomputable section
namespace OrdinarySchubert.Partitions.Complexity

open Equiv ThreePlane.Compute
open AlgebraicGeometry CategoryTheory
open ExplicitFlagAudit (BaseProduct Lift IsIncidence actsL)

theorem all_inputs : Correct LR.Complexity.Joint.solve Answer.invalid Answer.zero Answer.positive := by
  rw [show LR.Complexity.Joint.solve = classify from funext fun k => funext fun m => funext (LR.Complexity.Joint.solve_eq k m)]
  exact correct

variable (K : Type) [Field K] [CharZero K] (k m : ℕ) (l : List (List ℕ))
    {xs : List (ℕ × ℕ)}

theorem positive_iff (d : ℕ) (ys : List (ℕ × ℕ)) :
    LR.Complexity.Joint.solve k m l = .positive d ys ↔ Fits k m l ∧ 0 < d ∧
      Nat.card (Points K k m l) = d ∧ Indexed (Image K k m l) ys := by
  rw [LR.Complexity.Joint.solve_eq]
  exact OrdinarySchubert.Partitions.positive_iff K k m l d ys

theorem incidence (v : Fits k m l) :
    (∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i) ∧
    ∀ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i →
      Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card (Points K k m l) ∧
      (LR.Complexity.Joint.solve k m l = .zero ↔ IsEmpty (Lift i)) ∧
      (∀ d xs, LR.Complexity.Joint.solve k m l = .positive d xs ↔ 0 < d ∧ Nat.card (Lift i) = d ∧
        Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) xs) := by

  simp only [LR.Complexity.Joint.solve_eq]
  exact OrdinarySchubert.Partitions.incidence K k m l v

theorem incidence_unique {d : ℕ}
    (h : LR.Complexity.Joint.solve k m l = .positive d xs)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m)
    (hi : IsIncidence (padded k l) i) (ys : List (ℕ × ℕ)) :
    Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) ys ↔ ys = xs := by

  rw [LR.Complexity.Joint.solve_eq] at h
  exact OrdinarySchubert.Partitions.incidence_unique K k m l h i hi ys


/-- Check the sizes against the closed formula as well as its named bound. -/
theorem complexity (l : List (List ℕ)) :
    let a := min k m
    let t := a/2-2
    let E := 2^t * (a-2*t+2)-2
    let N := k+m
    let q := a/2-1
    let d := l.length
    let h := min N E
    LR.Complexity.Joint.spent k m l ≤ min
      ((min (a/2) (d/4)+1) * (2*(d+1)+q*(30*d+6*(2*h+1))) * 8^N)
      ((d+1) * LR.Complexity.Joint.fixedFactor a * (N+1)^(2*E-1)) :=
  LR.Complexity.Joint.bounds k m l

#print axioms all_inputs
#print axioms positive_iff
#print axioms incidence
#print axioms incidence_unique
#print axioms complexity
#print axioms LR.Complexity.Joint.positive
#print axioms LR.Complexity.Joint.bounds
#print axioms LR.Product.Atlas.Exact.tensor
#print axioms LR.Fast.trace_degree
#print axioms LR.Complexity.combined

end OrdinarySchubert.Partitions.Complexity

namespace OrdinarySchubert.Partitions.Screen

open Equiv ThreePlane.Compute
open AlgebraicGeometry CategoryTheory
open ExplicitFlagAudit (BaseProduct Lift IsIncidence actsL)

theorem all_inputs : Correct LR.Complexity.Screen.solve Answer.invalid Answer.zero Answer.positive := by
  rw [show LR.Complexity.Screen.solve = classify from funext fun k => funext fun m => funext (LR.Complexity.Screen.solve_eq k m)]
  exact correct

variable (K : Type) [Field K] [CharZero K] (k m : ℕ) (l : List (List ℕ))
    {xs : List (ℕ × ℕ)}

theorem positive_iff (d : ℕ) (ys : List (ℕ × ℕ)) :
    LR.Complexity.Screen.solve k m l = .positive d ys ↔ Fits k m l ∧ 0 < d ∧
      Nat.card (Points K k m l) = d ∧ Indexed (Image K k m l) ys := by
  rw [LR.Complexity.Screen.solve_eq]
  exact OrdinarySchubert.Partitions.positive_iff K k m l d ys

theorem incidence (v : Fits k m l) :
    (∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i) ∧
    ∀ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i →
      Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card (Points K k m l) ∧
      (LR.Complexity.Screen.solve k m l = .zero ↔ IsEmpty (Lift i)) ∧
      (∀ d xs, LR.Complexity.Screen.solve k m l = .positive d xs ↔ 0 < d ∧ Nat.card (Lift i) = d ∧
        Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) xs) := by

  simp only [LR.Complexity.Screen.solve_eq]
  exact OrdinarySchubert.Partitions.incidence K k m l v

theorem incidence_unique {d : ℕ}
    (h : LR.Complexity.Screen.solve k m l = .positive d xs)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m)
    (hi : IsIncidence (padded k l) i) (ys : List (ℕ × ℕ)) :
    Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) ys ↔ ys = xs := by

  rw [LR.Complexity.Screen.solve_eq] at h
  exact OrdinarySchubert.Partitions.incidence_unique K k m l h i hi ys


/-- Check the sizes against the closed formula as well as its named bound. -/
theorem complexity (l : List (List ℕ)) :
    let a := min k m
    let t := a/2-2
    let E := 2^t * (a-2*t+2)-2
    let N := k+m
    let q := a/2-1
    let d := l.length
    let h := min N E
    LR.Complexity.Screen.spent k m l ≤ d*a^2 + min
      ((min (a/2) (d/4)+1) * (2*(d+1)+q*(30*d+6*(2*h+1))) * 8^N)
      ((d+1) * LR.Complexity.Joint.fixedFactor a * (N+1)^(2*E-1)) :=
  LR.Complexity.Screen.bounds k m l

#print axioms all_inputs
#print axioms positive_iff
#print axioms incidence
#print axioms incidence_unique
#print axioms complexity
#print axioms LR.Complexity.Screen.positive
#print axioms LR.Complexity.Screen.bounds
#print axioms LR.Product.Atlas.Det.tensor
#print axioms LR.Product.Atlas.Det.tensor_bounds
#print axioms LR.Complexity.Screen.speed
#print axioms LR.Separation.compute_clear
#print axioms LR.Separation.no_uniform_exponent

end OrdinarySchubert.Partitions.Screen
