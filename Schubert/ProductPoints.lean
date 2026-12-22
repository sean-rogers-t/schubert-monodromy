module

public import Schubert.ProductPlane
public import Schubert.EqualityIdeal

@[expose] public section

/-! # Combining any family of marked points over fields -/

noncomputable section
namespace Schubert.Global
open Descent

variable {α β ι J : Type*} [Fintype α] [Fintype β] (K : J → Type*) [∀ j, Field (K j)]
  {c : ι → ℕ}

theorem product_inputs_ext {B C : Inputs (∀ j, K j) α β c}
    (h : ∀ j, mapInputs (Pi.evalRingHom K j) B = mapInputs (Pi.evalRingHom K j) C) : B = C := by
  suffices inputEqualityIdeal B C ≤ RingHom.ker (RingHom.id (∀ j, K j)) by
    simpa only [mapInputs_id] using (inputEqualityIdeal_iff _ _ _).mp this
  intro x hx
  change x = 0
  exact funext fun j => (inputEqualityIdeal_iff B C (Pi.evalRingHom K j)).mpr (h j) hx

theorem product_total (p : ∀ j, Total (K j) α β c) :
    ∃ q : Total (∀ j, K j) α β c, ∀ j, mapTotal (Pi.evalRingHom K j) q = p j := by
  let H := productPlane K (fun j => (p j).2.1)
  let B := fun i => productPlane K (fun j => (p j).1 i)
  let L := fun i => productPlane K (fun j => ((p j).2.2 i).val)
  have line (i : ι) : (L i).toSubmodule ≤ H.toSubmodule ⊓ (B i).toSubmodule := by
    intro x hx
    have mem := (productPlane_mem K (fun j => ((p j).2.2 i).val) x).mp hx
    exact ⟨(productPlane_mem K _ _).mpr (fun j => (((p j).2.2 i).property (mem j)).1),
      (productPlane_mem K _ _).mpr (fun j => (((p j).2.2 i).property (mem j)).2)⟩
  refine ⟨⟨B,H,fun i => ⟨L i,line i⟩⟩,fun j => ?_⟩
  exact total_ext (funext fun i => productPlane_eval K (fun t => (p t).1 i) j)
    (productPlane_eval K (fun t => (p t).2.1) j)
    (fun i => productPlane_eval K (fun t => ((p t).2.2 i).val) j)

end Schubert.Global
