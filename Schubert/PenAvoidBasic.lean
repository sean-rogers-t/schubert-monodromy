module

public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

/-! # Coordinates on a pencil with prescribed moving slots -/

namespace Schubert.PenAvoid

variable {J K : Type*} [Semiring K]

/-- A scalar pencil. The slots outside `e` are fixed. -/
def affine (e : J → Prop) [DecidablePred e] (x v : J → K) (t : K) : J → K :=
  fun j => x j + t * (if e j then v j else 0)

/-- At infinity, keep all fixed slots and take the leading coefficients
in the moving slots. -/
def infty (e : J → Prop) [DecidablePred e] (x v : J → K) : J → K :=
  fun j => if e j then v j else x j

@[simp] theorem affine_zero (e : J → Prop) [DecidablePred e] (x v : J → K) :
    affine e x v 0 = x := by
  funext j
  simp [affine]

end Schubert.PenAvoid
