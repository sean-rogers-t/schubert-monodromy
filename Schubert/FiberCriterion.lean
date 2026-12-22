module

public import Schubert.MarkedIncidence
public import Schubert.FiniteMarks

@[expose] public section

/-! # Finiteness of the global marked fiber over a field

Forgetting the marks is bijective on the finite locus. The statement
uses the whole product of Grassmannians, without a choice of charts.
-/

noncomputable section
namespace Schubert.Global
open Module Descent

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] {c : ι → ℕ}
  (B : Inputs K α β c)

abbrev underlying := fun i => (B i).toSubmodule

def fieldEquiv (pos : 0 < Fintype.card α + Fintype.card β) :
    Fiber B ≃ Marked (Fintype.card α) (underlying B) where
  toFun p := ⟨⟨p.1.toSubmodule,solution_dim _,solution_meets pos p⟩,
    fun i => ⟨(p.2 i).val.toSubmodule,line_dim pos _,(p.2 i).property⟩⟩
  invFun q := ⟨GrassField.ofSubmodule q.1.val _ (by
    rw [q.1.property.1,finrank_prod,finrank_pi,finrank_pi]),
    fun i => ⟨GrassField.ofSubmodule (q.2 i).val _ (by
      rw [(q.2 i).property.1,finrank_prod,finrank_pi,finrank_pi]
      omega), (q.2 i).property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_fiber_iff [Infinite K] (pos : 0 < Fintype.card α + Fintype.card β) :
    Finite (Fiber B) ↔
      Finite (Solutions (Fintype.card α) (underlying B)) ∧
      ∀ H : Solutions (Fintype.card α) (underlying B), ∀ i,
        finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1 := by
  rw [← finite_marked_iff (Fintype.card α) (underlying B)]
  exact ⟨fun _ => Finite.of_equiv _ (fieldEquiv B pos),
    fun _ => Finite.of_equiv _ (fieldEquiv B pos).symm⟩

def finiteForget [Infinite K] (pos : 0 < Fintype.card α + Fintype.card β)
    (fin : Finite (Fiber B)) : Fiber B ≃ Solutions (Fintype.card α) (underlying B) :=
  (fieldEquiv B pos).trans (forgetMarksEquiv _ _ ((finite_fiber_iff B pos).mp fin).2)

@[simp] theorem finiteForget_apply [Infinite K] (pos : 0 < Fintype.card α + Fintype.card β) (fin : Finite (Fiber B)) (p : Fiber B) :
    (finiteForget B pos fin p).val = p.1.toSubmodule := rfl

end Schubert.Global
