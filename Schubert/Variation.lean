module

public import Schubert.Branch

@[expose] public section

/-!
# Selecting a transverse column from active spanning

A column in the dual incidence differential has entries `v j a * b j k`.
Several columns may use the same first factor. The support of the unique
relation `x` singles out the active columns. If their first factors span,
any nonzero left nullvector detects a variation of some active column.
-/

namespace Schubert.Variation

open Matrix

variable {α β K : Type*} [Field K]

/-- The columns are the decomposable tensors `v j ⊗ b j`, in coordinates. -/
def frameMatrix (v : α × β → α → K) (b : α × β → β → K) :
    Matrix (α × β) (α × β) K :=
  Matrix.of fun r j => v j r.1 * b j r.2

variable [Fintype α] [Fintype β] [DecidableEq β]

private theorem pair_basis (y : α × β → K) (u : α → K) (k : β) :
    y ⬝ᵥ (fun r => u r.1 * (Pi.single k 1 : β → K) r.2) =
      (fun a => y (a, k)) ⬝ᵥ u := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [DecidableEq α]

/-- Some active first factor pairs nontrivially with a slice of `y`.
Thus a standard basis vector suffices for the second factor's velocity. -/
theorem exists_active_coordinate (v : α × β → α → K) (x y : α × β → K)
    (hy : y ≠ 0)
    (hspan : Submodule.span K {w | ∃ j, x j ≠ 0 ∧ v j = w} = ⊤) :
    ∃ j, x j ≠ 0 ∧ ∃ k : β,
      y ⬝ᵥ (fun r => v j r.1 * (Pi.single k 1 : β → K) r.2) ≠ 0 := by
  obtain ⟨⟨i, k⟩, hik⟩ := Function.ne_iff.mp hy
  let row := fun a => y (a, k)
  have hactive : ∃ j, x j ≠ 0 ∧ row ⬝ᵥ v j ≠ 0 := by
    by_contra hnone
    have hi : Pi.single i (1 : K) ∈
        Submodule.span K {w | ∃ j, x j ≠ 0 ∧ v j = w} := by
      rw [hspan]
      exact Submodule.mem_top
    have hz : row ⬝ᵥ Pi.single i (1 : K) = 0 := by
      refine Submodule.span_induction (p := fun u _ => row ⬝ᵥ u = 0)
        ?_ (dotProduct_zero _) ?_ ?_ hi
      · rintro w ⟨j, hj, rfl⟩
        by_contra hne
        exact hnone ⟨j, hj, hne⟩
      · intro u w _ _ hu hw
        rw [dotProduct_add, hu, hw, zero_add]
      · intro a w _ hw
        rw [dotProduct_smul, hw, smul_zero]
    rw [dotProduct_single_one] at hz
    exact hik hz
  obtain ⟨j, hj, hdetect⟩ := hactive
  refine ⟨j, hj, k, ?_⟩
  rw [pair_basis]
  exact hdetect

/-- Under active spanning, a corank-one frame matrix admits a variation
of one active second factor along which its determinant has a simple zero. -/
theorem simple_det_of_active_span (v : α × β → α → K) (b : α × β → β → K)
    (x y : α × β → K)
    (hnull : Module.finrank K (LinearMap.ker (frameMatrix v b).mulVecLin) = 1)
    (hright : frameMatrix v b *ᵥ x = 0) (hy : y ≠ 0)
    (hleft : y ᵥ* frameMatrix v b = 0)
    (hspan : Submodule.span K {w | ∃ j, x j ≠ 0 ∧ v j = w} = ⊤) :
    ∃ j, x j ≠ 0 ∧ ∃ d : β → K, ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      (frameMatrix v (Function.update b j (b j + t • d))).det = t * c := by
  obtain ⟨j, hj, k, hk⟩ := exists_active_coordinate v x y hy hspan
  let d : β → K := Pi.single k 1
  let u := fun r : α × β => v j r.1 * d r.2
  let D := (0 : Matrix (α × β) (α × β) K).updateCol j u
  have hcol : ∀ i l, l ≠ j → D i l = 0 := by
    intro i l h
    simp only [D, updateCol_ne h, Matrix.zero_apply]
  have hp : y ⬝ᵥ (D *ᵥ x) ≠ 0 := by
    unfold D
    rw [Branch.pairing_updateCol _ _ _ _ _ (vecMul_zero y)]
    exact mul_ne_zero hk hj
  obtain ⟨c, hc, hdet⟩ := Branch.simple_det_of_one_column (frameMatrix v b) D j x y
    hcol hnull hright hleft hp
  refine ⟨j, hj, d, c, hc, fun t => ?_⟩
  have hline : frameMatrix v (Function.update b j (b j + t • d)) =
      frameMatrix v b + t • D := by
    ext i l
    by_cases e : l = j
    · subst l
      simp only [frameMatrix, of_apply, Function.update_self, Pi.add_apply, Pi.smul_apply,
        Matrix.add_apply, Matrix.smul_apply, D, updateCol_self, u, smul_eq_mul, mul_add]
      rw [mul_left_comm (v j i.1) t (d i.2)]
    · simp only [frameMatrix, of_apply, Function.update_of_ne e, Matrix.add_apply,
        Matrix.smul_apply, hcol i l e, smul_zero, add_zero]
  rw [hline, hdet]

end Schubert.Variation
