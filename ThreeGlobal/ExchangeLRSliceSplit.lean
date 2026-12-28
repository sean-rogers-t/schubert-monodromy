module

public import ThreeGlobal.ExchangeLRSliceSides
public import ThreeGlobal.ExchangeLRSliceGraph
public import ThreeGlobal.ExchangeLRSliceJoint

/-! Index and count the complementary pairs in the special fiber of the diagonal. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent
variable [Fintype ι] [Fintype κ] {G : κ → Mat n n} {b : κ → Fin k → ℕ}
    {p : Fin k → Fin n}

abbrev Split (a : ι → Fin k → ℕ) (n : ℕ) :=
  {p : Fin k → Fin n // StrictMono p ∧ dim .upper p = total a}

abbrev Children (F : ι → Mat n n) (G : κ → Mat n n) (a : ι → Fin k → ℕ)
    (b : κ → Fin k → ℕ) (m : ℕ) :=
  Σ p : Split a n, Side .upper p.val F a m × Side .lower p.val G b m

structure Setup (F : ι → Mat n n) (G : κ → Mat n n) (a : ι → Fin k → ℕ)
    (b : κ → Fin k → ℕ) (m : ℕ) : Prop where
  s : Inside a n m
  t : Inside b n m
  h : Free F
  g : Free G
  add : total a + total b = k*m

theorem Setup.other (D : Setup F G a b m) (p : Split a n) :
    codim p.val = total b := by
  have t := dim_add p.property.1
  rw [show n-k=m by have := D.s.size; omega,p.property.2] at t
  exact Nat.add_left_cancel (t.trans D.add.symm)

theorem Setup.finite (D : Setup F G a b m) : Finite (Children F G a b m) := by
  have f (p : Split a n) : Finite (Side .upper p.val F a m × Side .lower p.val G b m) := by
    have := (left_count D.s D.h p.property.1 p.property.2).1
    have := (right_count D.t D.g p.property.1 (D.other p)).1
    infer_instance
  unfold Children
  infer_instance

open scoped Classical

theorem Setup.count (D : Setup F G a b m) :
    Nat.card (Children F G a b m) = ∑ p : Split a n,
      genericDegree ℚ n m (plus (label p.val) a) *
      genericDegree ℚ n m (plus (dualLabel p.val) b) := by
  have f (p : Split a n) : Finite (Side .upper p.val F a m × Side .lower p.val G b m) := by
    have := (left_count D.s D.h p.property.1 p.property.2).1
    have := (right_count D.t D.g p.property.1 (D.other p)).1
    infer_instance
  rw [Children,Nat.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.card_prod,(left_count D.s D.h p.property.1 p.property.2).2,
    (right_count D.t D.g p.property.1 (D.other p)).2]

end ThreePlane.Compute.LR.Slice
