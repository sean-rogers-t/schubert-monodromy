module

public import Schubert.FrameInputs

@[expose] public section

/-!
# Incidence data in arbitrary frames

The rows of a surjective system of equations are independent. Projecting
an input along the graph then recovers the coefficients of the lifts.
The remaining coefficient is determined by the nonzero marked vector.
-/

namespace Schubert.ChartInputs
open Module Framed

variable {K α β ι : Type*} [Field K] [Fintype β] [DecidableEq β]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a}

/-- A preimage of each coordinate vector tests the corresponding row coefficient. -/
theorem T_injective_of_surj (surj : ∀ i, Function.Surjective (N i)) (i : ι) :
    Function.Injective (T N i) := by
  intro t r h
  funext j
  obtain ⟨y, hy⟩ := surj i (Pi.single j 1)
  have eq := congrArg (fun u => y ⬝ᵥ u) h
  rw [dot_T, dot_T, hy, dotProduct_single, dotProduct_single, mul_one, mul_one] at eq
  exact eq

variable (X : (α → K) →ₗ[K] (β → K)) (L : Lifts K α β ι a)

theorem raw_inputMap_injective (marks : ∀ i, v i ≠ 0)
    (inj : ∀ i, Function.Injective (T N i)) (i : ι) :
    Function.Injective (inputMap v N X L i) := by
  rintro ⟨c, t⟩ ⟨d, r⟩ h
  have hh := congrArg (project X) h
  rw [project_input, project_input] at hh
  have ht := inj i hh
  subst r
  have he : c • v i + L i t = d • v i + L i t := congrArg Prod.fst h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (marks i)
  have eq := congrFun (add_right_cancel he) j
  exact Prod.ext (mul_right_cancel₀ hj eq) rfl

/-- A nonzero mark and independent projected columns suffice for the incidence
and dimension assertions, with no prescribed pivot positions. -/
theorem raw_fiber [Fintype α] [Fintype ι] (marks : ∀ i, v i ≠ 0)
    (inj : ∀ i, Function.Injective (T N i))
    (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (finite : Finite (Solutions (Fintype.card α) (inputs v N X L))) :
    FiberData (inc X) (inputs v N X L) a v (Fintype.card β) := by
  refine ⟨inc_injective X, by rw [finrank_prod, finrank_pi K (ι := β)], ?_, sizes,
    by rw [finrank_pi]; exact total, mark_mem v N X L, ?_, by rw [finrank_pi]; exact finite⟩
  · intro i
    rw [inputs, LinearMap.finrank_range_of_inj (raw_inputMap_injective X L marks inj i),
      finrank_prod, finrank_self, finrank_pi, Fintype.card_fin]
    have := sizes i
    omega
  · intro i hi
    exact marks i (congrArg Prod.fst hi)

end Schubert.ChartInputs
