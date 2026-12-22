module

public import Schubert.FrameReduction
public import Schubert.ChartInputs

@[expose] public section

/-!
# A tangent test shared by all lifts of the same frames

Apply the ambient functional `φ` to every input column, and move its
lower block by that scalar times `b i`. This target displacement uses
only the input frames. At any lift the reduced equations evaluate `φ`
on the corresponding marked vector.
-/

namespace Schubert.FrameMap

open Matrix

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}

/-- The target displacement induced in block `i` by the ambient map
`w ↦ (0, φ w • b i)`, which has rank at most one. -/
def displace (F : Target K α β d) (φ : ((α → K) × (β → K)) →ₗ[K] K)
    (b : ι → β → K) : Target K α β d :=
  ((fun i => φ (F.2.1 i, F.1 i) • b i), 0, 0,
    fun i => Matrix.of fun r j => φ ((F.2.2.1 i).col j, (F.2.2.2 i).col j) * b i r)

/-- Applying the displacement to a combination of columns has the same
effect as first taking the combination and then evaluating the functional. -/
theorem displace_mulVec (F : Target K α β d) (φ : ((α → K) × (β → K)) →ₗ[K] K)
    (b : ι → β → K) (i : ι) (t : Fin (d i) → K) :
    (displace F φ b).2.2.2 i *ᵥ t =
      φ (F.2.2.1 i *ᵥ t, F.2.2.2 i *ᵥ t) • b i := by
  have he : ((displace F φ b).2.2.2 i).mulVecLin =
      (φ.smulRight (b i)).comp ((F.2.2.1 i).mulVecLin.prod (F.2.2.2 i).mulVecLin) := by
    apply (Pi.basisFun K (Fin (d i))).ext
    intro j
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      LinearMap.prod_apply, Function.prod_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  exact LinearMap.congr_fun he t

variable [Fintype α]

/-- Subtracting the combination specified by the marked-line coordinates
recovers the graph mark from the first frame column. -/
theorem subtract_columns (z : Source K α β d) (i : ι) :
    ((forget z).2.1 i, (forget z).1 i) -
      ((forget z).2.2.1 i *ᵥ z.1.2 i, (forget z).2.2.2 i *ᵥ z.1.2 i) =
        ChartInputs.inc z.1.1.mulVecLin (z.2.1 i) := by
  simp only [forget, w0, Prod.mk_sub_mk, ChartInputs.inc_apply, Matrix.mulVecLin_apply,
    mulVec_add, add_mulVec, mulVec_mulVec, add_sub_cancel_right, add_assoc]

/-- The same displacement tests the marked vector at each lift, regardless
of the choice of the graph and the marked-line coordinates of that lift. -/
theorem displace_test (z : Source K α β d) (φ : ((α → K) × (β → K)) →ₗ[K] K)
    (b : ι → β → K) (i : ι) :
    (T z (displace (forget z) φ b)).1 i =
      φ (ChartInputs.inc z.1.1.mulVecLin (z.2.1 i)) • b i := by
  change φ ((forget z).2.1 i, (forget z).1 i) • b i - z.1.1 *ᵥ 0 -
      ((displace (forget z) φ b).2.2.2 i - z.1.1 * (0 : Matrix α (Fin (d i)) K)) *ᵥ
        z.1.2 i = _
  rw [mulVec_zero, sub_zero, Matrix.mul_zero, sub_zero, displace_mulVec,
    ← sub_smul, ← map_sub, subtract_columns]

end Schubert.FrameMap
