module

public import Schubert.GeneralBranch
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

/-!
# Closed points of the input and incidence schemes

The tuple and the marked solution are precisely what remains of a
section over an algebraically closed ground field. Under the closed
point identifications the incidence morphism forgets the solution.
-/

noncomputable section
namespace Schubert.Divisorial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Relative IsLocalRing

universe u
variable (K α β : Type u) [Field K] [Fintype α] [Fintype β] {ι : Type u}
    [Fintype ι] (a : ι → ℕ)

def inputSections :
    Inputs K α β (Model.inputRanks α β a) ≃
      {v : Spec ↧K ⟶ Base K α β a // v ≫ prod.fst = 𝟙 _} where
  toFun B := ⟨input K (a:=a) B,by rw [input,prod.lift_fst]; exact Spec.map_id _⟩
  invFun v := (problem α β a).target _ (v.val ≫ down K α β a)
  left_inv B := by
    dsimp only
    rw [input_down,Equiv.apply_symm_apply]
  right_inv v := by
    apply Subtype.ext
    apply prod.hom_ext
    · rw [v.property]
      exact (prod.lift_fst _ _).trans (Spec.map_id _)
    change input K _ ≫ down K α β a = v.val ≫ down K α β a
    rw [input_down,Equiv.symm_apply_apply]

def markedSections :
    Data K α β a ≃
      {v : Spec ↧K ⟶ Relative.Marked K α β a // v ≫ toField K α β a = 𝟙 _} where
  toFun T := ⟨marked K (a:=a) T,(marked_field K T).trans (Spec.map_id _)⟩
  invFun v := (problem α β a).source _ (v.val ≫ toAbsolute K α β a)
  left_inv T := by
    dsimp only
    rw [marked_absolute,Equiv.apply_symm_apply]
  right_inv v := by
    apply Subtype.ext
    apply marked_ext
    · rw [marked_absolute,Equiv.symm_apply_apply]
    rw [marked_field,v.property]; exact Spec.map_id _

variable [IsAlgClosed K]

def closedInputs :
    Inputs K α β (Model.inputRanks α β a) ≃ closedPoints (Base K α β a) := by
  have := base_structure_lfp K α β a
  exact (inputSections K α β a).trans (pointEquivClosedPoint prod.fst)

def closedMarked :
    Data K α β a ≃ closedPoints (Relative.Marked K α β a) := by
  have := marked_structure_lfp K α β a
  exact (markedSections K α β a).trans (pointEquivClosedPoint (toField K α β a))

theorem closedInputs_apply (B : Inputs K α β (Model.inputRanks α β a)) :
    (closedInputs K α β a B).val = input K (a:=a) B (closedPoint K) := rfl

theorem closedMarked_apply (T : Data K α β a) :
    (closedMarked K α β a T).val = point K T := rfl

theorem closed_projection (T : Data K α β a) :
    projection K α β a (closedMarked K α β a T).val = (closedInputs K α β a T.1).val :=
  project_point K T

end Schubert.Divisorial
