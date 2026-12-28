module

public import ThreeGlobal.ExchangeLRChart
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The derivative in the normalized unknowns and the dimension count. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}

private theorem col_add_left (M N : Mat n) (z : V n) :
    col (M + N) z = col M z + col N z := by
  funext i
  simp only [col, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem col_smul_left (r : ℂ) (M : Mat n) (z : V n) :
    col (r • M) z = r • col M z := by
  funext i
  simp only [col, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The first two output blocks measure the changes of the normalization.
The other two differentiate the equations at fixed input vectors. -/
def velocityMap (p : Anchor n ι) (x : Data n q d) (u : Point n ι) :
    Point n ι →ₗ[ℂ] Target q d where
  toFun := Velocity p x u
  map_add' v w := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · funext j
      exact col_add_left _ _ _
    funext i j
    simp only [Velocity, Prod.fst_add, Prod.snd_add, Pi.add_apply, col_add_left, det]
    ring
  map_smul' r v := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · funext j
      exact col_smul_left _ _ _
    funext i j
    simp only [Velocity, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, col_smul_left,
      det, RingHom.id_apply, smul_eq_mul]
    ring

theorem velocityMap_apply (p : Anchor n ι) (x : Data n q d) (u v : Point n ι) :
    velocityMap p x u v = Velocity p x u v := rfl

theorem Square.finrank_eq [Fintype ι] (s : Square n q d) :
    finrank ℂ (Point n ι) = finrank ℂ (Target q d) := by
  unfold Square at s
  simp only [Point, Target, Mat, U, finrank_prod, finrank_pi, finrank_pi_fintype,
    Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

end ThreePlane.Compute.LR.Chart
