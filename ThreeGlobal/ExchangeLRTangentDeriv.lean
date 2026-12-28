module

public import ThreeGlobal.ExchangeLRTangentData
import Schubert.PenSimpleGeneric

/-!
# Independent frame velocities

Differentiate the basis equations over the rationals. A prescribed
variation of each flag matrix can induce any variation of its product
with the pivot-normalized echelon matrix.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι : Type} {n k l : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n} {b : Mode}
  {F : ι → Mat n n} {X : Mat n k} {W : ι → Mat k k} {Z : ι → Mat n k}

private theorem leibniz (D : Derivation ℚ ℂ ℂ) (U : Mat n k) (V : Mat k l) :
    (U * V).map D = U.map D * V + U * V.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem fixed (D : Derivation ℚ ℂ ℂ) (hx : Normal b P X) :
    Moves b P (X.map D) := by
  intro i j h
  rw [Matrix.map_apply,hx.fixed i j h]
  split
  · exact D.map_one_eq_zero
  exact map_zero D

variable [Fintype ι]

private theorem prescribe (h : Free F) (hz : ∀ i, Upper (R i) (Z i)) (Y : ι → Mat n k) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ i, (F i).map D * Z i = Y i := by
  let A : ι → Mat k n := fun i => (1 : Mat n n).submatrix (R i) (Equiv.refl _)
  have e (i) : A i * Z i = 1 := by
    unfold A
    rw [Matrix.one_submatrix_mul]
    exact (hz i).1
  obtain ⟨D,d⟩ := Schubert.PenSimple.prescribe h
    (fun t => (Y t.1 * A t.1) t.2.2 t.2.1)
  have g (i : ι) : (F i).map D = Y i * A i := by
    ext r c
    exact d (i,c,r)
  exact ⟨D,fun i => by rw [g,Matrix.mul_assoc,e,Matrix.mul_one]⟩

theorem force (h : Free F) (hx : Normal b P X)
    (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) (Y : ι → Mat n k) :
    ∃ (U : Mat n k) (A : ι → Mat k k) (B : ι → Mat n k),
      Moves b P U ∧ (∀ i, Moves .upper (R i) (B i)) ∧
      ∀ i, U * W i + X * A i - F i * B i = Y i := by
  obtain ⟨D,hD⟩ := prescribe h hz Y
  refine ⟨X.map D,fun i => (W i).map D,fun i => (Z i).map D,
    fixed D hx,fun i => fixed D (b := .upper) (hz i),fun i => ?_⟩
  have t := congrArg (fun M => M.map D) (sol i)
  rw [leibniz,leibniz,hD] at t
  exact sub_eq_iff_eq_add.mpr t

end ThreePlane.Compute.LR.Tangent
