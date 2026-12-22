module

public import Schubert.EqualityIdeal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! # The closed incidence equations on a product of Grassmannians

On any family of inputs, a proposed solution, and a tuple of lines,
the two containments for every line give a single ideal of the base
ring. Its formation commutes with arbitrary changes of coefficients.
The vanishing criterion works with all ring-valued points, including
nonreduced test rings.
-/

noncomputable section
namespace Schubert.Global
open Module Descent

abbrev AmbientTuple (R α β : Type*) [CommRing R] [Fintype α] [Fintype β]
    {ι : Type*} (c : ι → ℕ) :=
  Inputs R α β c × Plane R α β (Fintype.card β) × (ι → Line R α β)

variable {R S T α β ι : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fintype α] [Fintype β] {c : ι → ℕ}

def mapAmbientTuple (φ : R →+* S) (p : AmbientTuple R α β c) : AmbientTuple S α β c :=
  (mapInputs φ p.1, mapPlane φ p.2.1, fun i => mapPlane φ (p.2.2 i))

@[simp] theorem mapAmbientTuple_id (p : AmbientTuple R α β c) :
    mapAmbientTuple (RingHom.id R) p = p :=
  Prod.ext (mapInputs_id _) (Prod.ext (mapPlane_id _) (funext fun _ => mapPlane_id _))

theorem mapAmbientTuple_comp (φ : R →+* S) (ψ : S →+* T) (p : AmbientTuple R α β c) :
    mapAmbientTuple (ψ.comp φ) p = mapAmbientTuple ψ (mapAmbientTuple φ p) :=
  Prod.ext (mapInputs_comp _ _ _) (Prod.ext (mapPlane_comp _ _ _)
    (funext fun _ => mapPlane_comp _ _ _))

def incidenceIdeal (p : AmbientTuple R α β c) : Ideal R :=
  ⨆ i, containmentIdeal (p.2.2 i) p.2.1 ⊔ containmentIdeal (p.2.2 i) (p.1 i)

theorem incidenceIdeal_iff (p : AmbientTuple R α β c) (φ : R →+* S) :
    incidenceIdeal p ≤ RingHom.ker φ ↔ ∀ i,
      (mapPlane φ (p.2.2 i)).toSubmodule ≤ (mapPlane φ p.2.1).toSubmodule ⊓
        (mapPlane φ (p.1 i)).toSubmodule := by
  simp only [incidenceIdeal,iSup_le_iff,sup_le_iff,containmentIdeal_iff,le_inf_iff]

theorem incidenceIdeal_eq_bot (p : AmbientTuple R α β c) :
    incidenceIdeal p = ⊥ ↔ ∀ i,
      (p.2.2 i).toSubmodule ≤ p.2.1.toSubmodule ⊓ (p.1 i).toSubmodule := by
  have k : RingHom.ker (RingHom.id R) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  simpa only [k,le_bot_iff,mapPlane_id] using
    incidenceIdeal_iff p (RingHom.id R)

theorem incidenceIdeal_map_iff (φ : R →+* S) (p : AmbientTuple R α β c) (ψ : S →+* T) :
    Ideal.map φ (incidenceIdeal p) ≤ RingHom.ker ψ ↔
      incidenceIdeal (mapAmbientTuple φ p) ≤ RingHom.ker ψ := by
  rw [Ideal.map_le_iff_le_comap,show Ideal.comap φ (RingHom.ker ψ) =
    RingHom.ker (ψ.comp φ) from rfl,incidenceIdeal_iff,incidenceIdeal_iff]
  simp only [mapPlane_comp,mapAmbientTuple,mapInputs]

/-- Testing on the two quotient maps gives equality of the ideals
themselves, preserving all nilpotent structure. -/
theorem incidenceIdeal_map (φ : R →+* S) (p : AmbientTuple R α β c) :
    Ideal.map φ (incidenceIdeal p) = incidenceIdeal (mapAmbientTuple φ p) := by
  have cmp (I : Ideal S) := incidenceIdeal_map_iff φ p (Ideal.Quotient.mk I)
  simp only [Ideal.mk_ker] at cmp
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

/-- Marked incidence is the zero locus of the indicated ideal. -/
def totalEquiv (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] {ι : Type*} (c : ι → ℕ) :
    Total R α β c ≃ {p : AmbientTuple R α β c // incidenceIdeal p = ⊥} where
  toFun x := ⟨(x.1,x.2.1,fun i => (x.2.2 i).val),
    (incidenceIdeal_eq_bot _).mpr (fun i => (x.2.2 i).property)⟩
  invFun p := ⟨p.val.1,p.val.2.1,fun i =>
    ⟨p.val.2.2 i,(incidenceIdeal_eq_bot _).mp p.property i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem totalEquiv_map (φ : R →+* S) (x : Total R α β c) :
    (totalEquiv S α β c (mapTotal φ x)).val =
      mapAmbientTuple φ (totalEquiv R α β c x).val := rfl

end Schubert.Global
