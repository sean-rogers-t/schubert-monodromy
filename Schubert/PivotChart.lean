module

public import Schubert.GlobalPlane

@[expose] public section

/-! # Pivot charts for Grassmannian points -/

noncomputable section
namespace Schubert.Atlas
open Schubert.Descent Module

variable {R S K α β : Type*} [CommRing R] [CommRing S] [Field K]
  [Fintype α] [Fintype β] {n : ℕ}

/-- Standard vectors in the split ambient module. -/
def std (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] :
    Basis (α ⊕ β) R ((α → R) × (β → R)) := by
  classical
  exact (Pi.basisFun R (α ⊕ β)).map (LinearEquiv.sumArrowLequivProdArrow α β R R)

def IsChart (p : Fin n → α ⊕ β) (P : Plane R α β n) : Prop :=
  Submodule.span R (Set.range fun i => P.toSubmodule.mkQ (std R α β (p i))) = ⊤

theorem map_std (φ : R →+* S) (i : α ⊕ β) :
    mapAmbient φ (std R α β i) = std S α β i := by
  classical
  apply Prod.ext <;> funext j <;> simp [std, Pi.basisFun_apply,
    LinearEquiv.sumArrowLequivProdArrow, mapAmbient, Pi.single_apply, apply_ite φ]

end Schubert.Atlas
