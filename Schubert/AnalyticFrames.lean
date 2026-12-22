module

public import Schubert.Sheets

@[expose] public section

/-!
# Moving frames over the locus of algebraically independent inputs

These spaces use *frames* and a graph chart. Over ℂ they are auxiliary
spaces for constructing loops. The base here is a subset of the
space of frames, not the transverse locus on the Grassmannian.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap

variable (K α β : Type) [Field K] [CharZero K] [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ)

abbrev Base := {y : Target K α β (fun i => Fintype.card β - a i) //
  AlgebraicIndependent ℚ (tEquiv (a:=a) y)}

abbrev Source := {z : SFrame K α β a // AlgebraicIndependent ℚ (values (a:=a) z)}

def projection : Source K α β a → Base K α β a := fun z => ⟨FrameMap.forget z.val,z.property⟩

end Schubert.Analytic
