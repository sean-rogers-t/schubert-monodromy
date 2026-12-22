module

public import Schubert.GlobalProjection
public import Schubert.FiberCriterion
public import Schubert.FieldFaithful
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # The geometric marked fiber controls rational solutions

Finiteness is tested once on the entire marked fiber over an algebraic
closure. Extending scalars is faithful on the marked fiber. In particular
the two finiteness tests in the moving calculation can use the same
geometric hypothesis.
-/

noncomputable section
namespace Schubert.Global
open Descent Module

variable {K E α β ι : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype α] [Fintype β] {c : ι → ℕ} {n : ℕ}

theorem plane_injective :
    Function.Injective (mapPlane (α:=α) (β:=β) (n:=n) (algebraMap K E)) := by
  intro P Q eq
  apply Grassmannian.ext
  apply Submodule.ext
  intro x
  rw [← span_reflects (E:=E) P.toSubmodule x, ← span_reflects (E:=E) Q.toSubmodule x]
  change mapAmbient (algebraMap K E) x ∈ (mapPlane (algebraMap K E) P).toSubmodule ↔
    mapAmbient (algebraMap K E) x ∈ (mapPlane (algebraMap K E) Q).toSubmodule
  rw [eq]

theorem fiber_ext {B : Inputs K α β c} {p q : Fiber B} (h : p.1 = q.1)
    (l : ∀ i, (p.2 i).val = (q.2 i).val) : p = q := by
  rcases p with ⟨H,L⟩
  rcases q with ⟨H',L'⟩
  change H = H' at h
  subst H'
  exact congrArg (Sigma.mk H) (funext fun i => Subtype.ext (l i))

theorem fiber_injective (B : Inputs K α β c) :
    Function.Injective (mapFiber (B:=B) (algebraMap K E)) := by
  intro p q eq
  apply fiber_ext
  · exact plane_injective (E:=E) (congrArg Sigma.fst eq)
  · intro i
    exact plane_injective (E:=E) (congrArg (fun q => (q.2 i).val) eq)

/-- A criterion on the whole geometric marked fiber, without a frame choice. -/
def FiniteGeometric (B : Inputs K α β c) : Prop :=
  Finite (Fiber (mapInputs (algebraMap K (AlgebraicClosure K)) B))

variable (B : Inputs K α β c)

theorem FiniteGeometric.rational (h : FiniteGeometric B) : Finite (Fiber B) := by
  let _ : Finite (Fiber (mapInputs (algebraMap K (AlgebraicClosure K)) B)) := h
  exact Finite.of_injective _ (fiber_injective (E:=AlgebraicClosure K) B)

theorem rational_solutions [Infinite K] (pos : 0 < Fintype.card α + Fintype.card β)
    (h : FiniteGeometric B) :
    Finite (Solutions (Fintype.card α) (underlying B)) :=
  ((finite_fiber_iff B pos).mp (h.rational B)).1

end Schubert.Global
