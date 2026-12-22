module

public import Schubert.SheetsDescent

@[expose] public section

/-!
# Base change on the geometric solution planes

A finite marked incidence fiber over an algebraically closed field has
a bijective map on ordinary solution sets after any field extension.
The change on a solution is exactly base change of its Grassmannian point.
-/

noncomputable section
namespace Schubert.Sheets
open Intrinsic Module Global Descent

universe u
variable {K E α β ι : Type u} [Field K] [Field E] [Fintype α] [Fintype β] {c : ι → ℕ}
  {P : ι → Submodule K (Ambient K α β)} {Q : ι → Submodule E (Ambient E α β)}

def plane (H : Solutions (Fintype.card α) P) : SolutionsGr K α β :=
  GrassField.ofSubmodule H.val _ (by rw [H.property.1,finrank_prod,finrank_pi,finrank_pi])

theorem plane_inj :
    Function.Injective (plane (P:=P)) := by
  intro H H' h
  exact Subtype.ext (congrArg Grassmannian.toSubmodule h)

def fromMarked {B : Inputs K α β c}
    (dim : 0 < Fintype.card α + Fintype.card β) (p : Global.Fiber B) :
    Solutions (Fintype.card α) (underlying B) :=
  ⟨p.1.toSubmodule,solution_dim _,solution_meets dim p⟩

/-- Marking choices are used to prove incidence after extension. They do
not appear in the resulting plane. -/
theorem extended_meets (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (ρ : K →+* E)
    (H : Solutions (Fintype.card α) (underlying B)) : ∀ i,
    Meets (mapPlane ρ (plane H)).toSubmodule (underlying (mapInputs ρ B) i) := by
  obtain ⟨m⟩ := marks_nonempty H
  let p := (fieldEquiv B dim).symm ⟨H,m⟩
  exact solution_meets dim (mapFiber ρ p)

def change (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (ρ : K →+* E)
    (agree : underlying (mapInputs ρ B) = Q)
    (H : Solutions (Fintype.card α) (underlying B)) :
    Solutions (Fintype.card α) Q :=
  ⟨(mapPlane ρ (plane H)).toSubmodule,solution_dim _,fun i => by
    rw [← agree]
    exact extended_meets dim B ρ H i⟩

theorem change_inj (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (ρ : K →+* E)
    (agree : underlying (mapInputs ρ B) = Q) : Function.Injective (change dim B ρ agree) := by
  let := ρ.toAlgebra
  intro H H' he
  apply plane_inj
  apply Global.plane_injective (E:=E)
  exact Grassmannian.ext (congrArg Subtype.val he)

variable [Finite ι] [IsAlgClosed K]

theorem change_surj (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (fin : Finite (Global.Fiber B)) (ρ : K →+* E)
    (agree : underlying (mapInputs ρ B) = Q) : Function.Surjective (change dim B ρ agree) := by
  subst Q
  intro H
  obtain ⟨m⟩ := marks_nonempty H
  let p := (fieldEquiv (mapInputs ρ B) dim).symm ⟨H,m⟩
  obtain ⟨P,e⟩ := solution_descends (Atlas.incidenceModel α β c) B fin ρ p
  exact ⟨fromMarked dim P,Subtype.ext (congrArg Grassmannian.toSubmodule e)⟩

def changeEquiv (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (fin : Finite (Global.Fiber B)) (ρ : K →+* E)
    (agree : underlying (mapInputs ρ B) = Q) :
    Solutions (Fintype.card α) (underlying B) ≃ Solutions (Fintype.card α) Q :=
  Equiv.ofBijective (change dim B ρ agree)
    ⟨change_inj dim B ρ agree,change_surj dim B fin ρ agree⟩

theorem plane_change (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) (fin : Finite (Global.Fiber B)) (ρ : K →+* E)
    (agree : underlying (mapInputs ρ B) = Q) (H) :
    plane (changeEquiv dim B fin ρ agree H) = mapPlane ρ (plane H) :=
  Grassmannian.ext rfl

end Schubert.Sheets
