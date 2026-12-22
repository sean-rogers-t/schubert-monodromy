module

public import Schubert.Differential
import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace Schubert.FrameMap
open Matrix Augmented

variable {R α β ι : Type*} [CommRing R] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}

/-- The determinant annihilates the cokernel of the framed differential.
Apply the adjugate on the augmented block and scale the remaining coordinates. -/
theorem scaled_preimage (e : (ι × β) ≃ Out α β ι a)
    (z : Source R α β (fun i => Fintype.card β - a i))
    (y : Target R α β (fun i => Fintype.card β - a i)) :
    ∃ x, differential z x = (raw e z.2.1 z.2.2.2).det • y := by
  let A := raw e z.2.1 z.2.2.2
  let u := targetChange z y
  refine ⟨(sourceChange e z).symm (A.adjugate *ᵥ u.1, A.det • u.2), ?_⟩
  apply (targetChange z).injective
  rw [differential_apply, differential_block, map_smul]
  refine Prod.ext ?_ rfl
  change A *ᵥ (A.adjugate *ᵥ u.1) = A.det • u.1
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

end Schubert.FrameMap
