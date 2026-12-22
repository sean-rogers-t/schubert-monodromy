module

public import Schubert.Stacked

@[expose] public section

/-!
# Moving the selected systems of equations

One functional per block, normalized on the nonzero coefficient u i,
gives a linear choice of simultaneous perturbations of all equation rows.
-/

namespace Schubert.Stacked

variable {K β ι : Type*} [Field K]

/-- The infinitesimal motion of block i can take any prescribed value
N(w i) in that block when evaluated on u i. -/
theorem exists_motion (s : Finset ι) (a : ι → ℕ) {m : ℕ}
    (N : (β → K) →ₗ[K] (Rows s a m → K)) (u : ι → β → K)
    (hu : ∀ i : s, u i ≠ 0) :
    ∃ A : (s → β → K) →ₗ[K] ((β → K) →ₗ[K] (Rows s a m → K)),
      ∀ (w : s → β → K) (i : s) (j : Fin (m - a i)),
        A w (u i) ⟨i, j⟩ = N (w i) ⟨i, j⟩ := by
  choose φ hφ using fun i : s ↦ Module.Projective.exists_dual_eq_one K (hu i)
  let A : (s → β → K) →ₗ[K] ((β → K) →ₗ[K] (Rows s a m → K)) :=
    { toFun := fun w ↦ LinearMap.pi fun p : Rows s a m ↦ N (w p.1) p • φ p.1
      map_add' := by
        intro w z
        apply LinearMap.ext
        intro y
        funext p
        simp [add_mul]
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro y
        funext p
        simp [mul_assoc] }
  exact ⟨A, fun w i j ↦ by simp [A, hφ]⟩

end Schubert.Stacked
