import Schubert.BValProjection
import Schubert.BValParity

open Schubert Schubert.OneInput Schubert.PenFlag Schubert.BVal
open scoped Classical

#print axioms projection_open
#print axioms ordinary_connected
#print axioms ordinary_infinity
#print axioms square_circle
#print axioms Labels.local_injective
#print axioms Labels.changes
#print axioms genuine_swap
#print axioms even_jumps
#print axioms parity

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} {i : ι} {P : Flag ℂ α β a i} {d : ℕ}
    {T : Finset ℝ} {F : Bool → ℝ × ℝ → Base P} {A : Bool → Fin d → ℝ × ℝ → Total P}

example (H : PencilTheorem P d) (B : Hemispheres (branchValues P) T F)
    (L : Labels (projection P) (branchValues P) F A)
    (cf : ∀ j, ContinuousOn (F j) (Metric.closedBall 0 1)) :
    Even (branchValues P).ncard := by
  apply parity B L cf H.finite
  · intro b hb
    simpa only [ite_eq_left hb] using (H.fiber_size b).2
  · intro b hb
    obtain ⟨z,hz,two,_⟩ := (H.simple b hb).2.2.2.1
    exact ⟨z,hz,two⟩

