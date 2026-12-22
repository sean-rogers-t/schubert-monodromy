module

public import Schubert.AffineChart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Coordinate changes in the quotient basis

Write the ambient vectors in the p-basis of the quotient. A new list q
is a chart precisely when the columns indexed by q form an invertible
square submatrix. These identities work over arbitrary commutative rings.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent Matrix CategoryTheory

universe u
variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ}
  {p q r : Fin n → α ⊕ β} {R : Type u} [CommRing R]
  {P : Plane R α β n}

def coordMatrix (h : IsChart p P) : Matrix (Fin n) (α ⊕ β) R :=
  Matrix.of fun i j => chartCoords p P h j i

def coordBlock (h : IsChart p P) (q : Fin n → α ⊕ β) : Matrix (Fin n) (Fin n) R :=
  (coordMatrix h).submatrix id q

theorem coordBlock_self (h : IsChart p P) : coordBlock h p = 1 := by
  ext i j
  change chartCoords p P h (p j) i = _
  rw [chartCoords_pivot]
  by_cases e : i = j <;> simp [e,Matrix.one_apply]

theorem coordBlock_mulVec (h : IsChart p P) (q : Fin n → α ⊕ β) (v : Fin n → R) :
    coordBlock h q *ᵥ v =
      (chartBasis p P h).equivFun
        (∑ i, v i • P.toSubmodule.mkQ (std R α β (q i))) := by
  funext i
  rw [mulVec_apply,dotProduct,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul,mul_comm]
  rfl

theorem coordBlock_change (h : IsChart p P) (k : IsChart q P) :
    coordBlock h q * coordMatrix k = coordMatrix h := by
  ext i j
  change (coordBlock h q *ᵥ chartCoords q P k j) i = chartCoords p P h j i
  rw [coordBlock_mulVec]
  simp only [← chartBasis_apply q P k]
  have e : ∑ t, chartCoords q P k j t • chartBasis q P k t =
      P.toSubmodule.mkQ (std R α β j) :=
    (chartBasis q P k).sum_repr _
  rw [e]
  rfl

theorem coordBlock_cocycle (h : IsChart p P) (k : IsChart q P)
    (r : Fin n → α ⊕ β) :
    coordBlock h q * coordBlock k r = coordBlock h r := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun M => M i (r j)) (coordBlock_change h k)

theorem coordBlock_iff (h : IsChart p P) (q : Fin n → α ⊕ β) :
    IsChart q P ↔ IsUnit (coordBlock h q).det := by
  constructor
  · intro k
    exact Matrix.isUnit_det_of_right_inverse
      ((coordBlock_cocycle h k p).trans (coordBlock_self h))
  · intro hu
    apply top_unique
    intro y _
    obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨_,Matrix.mul_nonsing_inv (coordBlock h q) hu⟩) ((chartBasis p P h).equivFun y)
    rw [coordBlock_mulVec] at hv
    rw [← (chartBasis p P h).equivFun.injective hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem coordMatrix_transition (h : IsChart p P) (k : IsChart q P) :
    coordMatrix k = (coordBlock h q)⁻¹ * coordMatrix h := by
  rw [← coordBlock_change h k,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((coordBlock_iff h q).mp k),Matrix.one_mul]

end Schubert.Atlas
