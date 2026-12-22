module

public import Schubert.AnalyticCount
public import Schubert.ModelComparison
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The transverse problem on the complex Grassmannians

The base consists of the actual input planes for which every solution
meets each input in a line and satisfies the intrinsic regularity test.
There is no chart condition, enumeration of the solutions, or prescribed
cardinality in this definition.
-/

noncomputable section
namespace Schubert.Analytic
open Global Module

variable (α β : Type) [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ)

abbrev Space := Global.Inputs ℂ α β (Global.Model.inputRanks α β a)

variable {α β a} in
def Transverse (B : Space α β a) : Prop :=
  ∀ H : Solutions (Fintype.card α) (underlying B),
    (∀ i, finrank ℂ (H.val ⊓ (B i).toSubmodule : Submodule ℂ _) = 1) ∧
      Intrinsic.Regular H.val (underlying B)

abbrev Locus := {B : Space α β a // Transverse (a:=a) B}

abbrev Incidence := {x : Locus α β a × Intrinsic.SolutionsGr ℂ α β //
  ∀ i, Meets x.2.toSubmodule (x.1.val i).toSubmodule}

def project : Incidence α β a → Locus α β a := fun x => x.val.1

variable {α β a}

def solutions (B : Locus α β a) :
    {x : Incidence α β a // project α β a x = B} ≃
    Solutions (Fintype.card α) (underlying B.val) where
  toFun x := ⟨x.val.val.2.toSubmodule, solution_dim _, by
    intro i
    exact (congrArg (fun C : Locus α β a => Meets x.val.val.2.toSubmodule
      (C.val i).toSubmodule) x.property).mp (x.val.property i)⟩
  invFun H := ⟨⟨(B,GrassField.ofSubmodule H.val _ (by
    rw [H.property.1,finrank_prod,finrank_pi,finrank_pi])),H.property.2⟩,rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  right_inv _ := rfl

end Schubert.Analytic
