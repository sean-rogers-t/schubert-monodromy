module

public import ThreePlane.MinorLift
public import ThreePlane.Ramification

/-!
# The obstruction for the actual rank minors

A fixed-input second-order deformation at a solution in the generic
divisorial fiber must have zero Grassmannian velocity. The proof reads
both the first and second lifting conditions from the minors.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
  [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
  {H : Submodule L (Fin n → L)} {A B : End L (Fin n → L)}

/-- Every prescribed Schubert step lifts under the rank-minor equations.
Exact ranks are obtained from divisoriality for all the steps at once. -/
theorem generic_secondLift_of_minors (p : Shape a n m) (d : Divisorial K g)
    (h : Solution g a m H)
    (hm : ∀ i j, SchubertMinors H (steps g a m i j) (j.val + 1) A B) :
    ∀ i j, SecondLift H (steps g a m i j) A B :=
  fun i j ↦ (hm i j).secondLift (exact_ranks p d h i j)

/-- For solution planes of dimension at most three, rank minors vanishing
modulo the cube of the parameter force the first-order motion to preserve
the solution plane. No criticality assumption is needed in the hypotheses. -/
theorem generic_minor_velocity_zero (p : Shape a n m) (witness : Positive F a n m)
    (d : Divisorial K g) (hf : (solutions g a m).Finite)
    (hk : k ≤ 3) (h : Solution g a m H)
    (hm : ∀ i j, SchubertMinors H (steps g a m i j) (j.val + 1) A B) :
    action H A = 0 := by
  have hl := generic_secondLift_of_minors p d h hm
  by_contra hn
  have hc : CriticalAt H (steps g a m) A := by
    refine ⟨?_, hn⟩
    intro i j v hv
    simpa using (hl i j).first_order v hv
  exact (generic_ramification p witness d hf hk h ⟨A, hc⟩).2.2 A B hc hl

end ThreePlane.Frame
