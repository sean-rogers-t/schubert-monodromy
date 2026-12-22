module

public import Schubert.FrameMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Reducing the differential in moving frames

Two triangular changes of variables isolate the equations for the
graph and the marks. Both have explicit inverses over the coefficient
ring. The other coordinates pass through the reduced differential
unchanged.
-/

namespace Schubert.FrameMap

open Matrix

variable {R α β ι : Type*} [CommRing R] [Fintype α] {d : ι → ℕ}

/-- Retain the variations of the graph, the marks and the upper frame
blocks. Replace the other two variations by those of `W₀` and `D`. -/
def S (z : Source R α β d) : Source R α β d ≃ₗ[R] Source R α β d where
  toFun dz := (dz.1, (lin z dz).2)
  invFun u := (u.1,
    (fun i => u.2.1 i - z.2.2.1 i *ᵥ u.1.2 i - u.2.2.1 i *ᵥ z.1.2 i),
    u.2.2.1, fun i => u.2.2.2 i - (u.1.1 * z.2.2.1 i + z.1.1 * u.2.2.1 i))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mulVec, mulVec_add]
      abel
    · funext i
      simp only [lin, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
      abel
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mulVec,
        mulVec_smul, smul_add, RingHom.id_apply]
    · funext i
      simp only [lin, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, RingHom.id_apply]
  left_inv x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, add_sub_cancel_right]
    · funext i
      simp only [lin, add_sub_cancel_left]
  right_inv x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, sub_add_cancel]
    · funext i
      simp only [lin, add_sub_cancel]

/-- Subtract the contributions from the last three target coordinates
from the variation of the first lower column. -/
def T (z : Source R α β d) : Target R α β d ≃ₗ[R] Target R α β d where
  toFun w := ((fun i => w.1 i - z.1.1 *ᵥ w.2.1 i -
    (w.2.2.2 i - z.1.1 * w.2.2.1 i) *ᵥ z.1.2 i), w.2)
  invFun w := ((fun i => w.1 i + (w.2.2.2 i - z.1.1 * w.2.2.1 i) *ᵥ z.1.2 i +
    z.1.1 *ᵥ w.2.1 i), w.2)
  map_add' x y := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add, Matrix.mul_add,
      sub_mulVec, add_mulVec]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul, Matrix.mul_smul,
      ← smul_sub, smul_mulVec, RingHom.id_apply]
  left_inv x := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [sub_add_cancel]
  right_inv x := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [add_sub_cancel_right]

@[simp] theorem S_fst (z dz : Source R α β d) : (S z dz).1 = dz.1 := rfl

@[simp] theorem S_symm_fst (z u : Source R α β d) : ((S z).symm u).1 = u.1 := rfl

/-- In the new target coordinates the only remaining equations are
`dX(vᵢ) + Bᵢ dlᵢ`. -/
theorem reduction (z dz : Source R α β d) :
    T z (lin z dz) =
      ((fun i => dz.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ dz.1.2 i), (S z dz).2) := by
  refine Prod.ext ?_ rfl
  funext i
  change dz.1.1 *ᵥ w0 z i + z.1.1 *ᵥ dw0 z dz i + dz.2.2.2 i *ᵥ z.1.2 i +
      z.2.2.2 i *ᵥ dz.1.2 i - z.1.1 *ᵥ dw0 z dz i -
      (dz.1.1 * z.2.2.1 i + z.1.1 * dz.2.2.1 i + dz.2.2.2 i - z.1.1 * dz.2.2.1 i) *ᵥ
        z.1.2 i = dz.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ dz.1.2 i
  rw [w0, mulVec_add, mulVec_mulVec, sub_mulVec, add_mulVec, add_mulVec]
  abel

/-- Over an arbitrary commutative ring the differential is equivalent
to the direct sum of the graph-and-mark equations and the identity. -/
theorem block_form (z u : Source R α β d) :
    T z (lin z ((S z).symm u)) =
      ((fun i => u.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ u.1.2 i), u.2) := by
  rw [reduction, LinearEquiv.apply_symm_apply, S_symm_fst]

end Schubert.FrameMap
