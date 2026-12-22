module

public import Schubert.PermuteGraphRows
public import Schubert.Represented

@[expose] public section

/-! # The row permutation action on all families

The action also permutes the solution and the actual lines, and is
natural for every scalar extension. This avoids any global choice of
bases for the bundles on a non-field test ring.
-/

noncomputable section
namespace Schubert.Reindex
open Global Descent Module

variable {R S α β ι : Type*} [CommRing R] [CommRing S] [Fintype α] [Fintype β]
    {c : ι → ℕ} {n : ℕ} (p : Equiv.Perm (α ⊕ β))

def turn (N : Plane R α β n) : Plane R α β n :=
  let Q := N.toSubmodule.map (rows R p).toLinearMap
  let e := Submodule.Quotient.equiv N.toSubmodule Q (rows R p) rfl
  { toSubmodule := Q
    finite_quotient := Module.Finite.equiv e
    projective_quotient := Module.Projective.of_equiv e
    rankAtStalk_eq := fun x => by
      rw [Module.rankAtStalk_eq_of_equiv e.symm]
      exact N.rankAtStalk_eq _ }

omit [Fintype α] [Fintype β] in
@[simp] theorem turn_submodule (N : Plane R α β n) :
    (turn p N).toSubmodule = N.toSubmodule.map (rows R p).toLinearMap := rfl

theorem undo {M : Type*} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] M)
    (U : Submodule R M) : (U.map e.toLinearMap).map e.symm.toLinearMap = U := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (e.symm_apply_apply x).symm ▸ hx
  · intro x hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩

omit [Fintype α] [Fintype β] in
@[simp] theorem turn_inverse (N : Plane R α β n) : turn p.symm (turn p N) = N :=
  Grassmannian.ext (undo (rows R p) _)

omit [Fintype α] [Fintype β] in
theorem turn_ambient (φ : R →+* S) (x : (α → R) × (β → R)) :
    mapAmbient φ (rows R p x) = rows S p (mapAmbient φ x) := by
  have he (i : α ⊕ β) : φ (coord x i) = coord (mapAmbient φ x) i := by
    cases i <;> rfl
  exact Prod.ext (funext fun i => he (p (.inl i))) (funext fun i => he (p (.inr i)))

theorem turn_natural (φ : R →+* S) (N : Plane R α β n) :
    mapPlane φ (turn p N) = turn p (mapPlane φ N) := by
  apply Grassmannian.ext
  change Submodule.span S (mapAmbient φ '' ((N.toSubmodule.map
    (rows R p).toLinearMap) : Set _)) =
    (Submodule.span S (mapAmbient φ '' (N.toSubmodule : Set _))).map (rows S p).toLinearMap
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(turn_ambient p φ x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,turn_ambient p φ x⟩

def turnInputs (B : Inputs R α β c) : Inputs R α β c := fun i => turn p (B i)

def turnTotal (T : Total R α β c) : Total R α β c :=
  ⟨turnInputs p T.1, turn p T.2.1, fun i => ⟨turn p (T.2.2 i).val,
    le_inf (Submodule.map_mono ((T.2.2 i).property.trans inf_le_left))
      (Submodule.map_mono ((T.2.2 i).property.trans inf_le_right))⟩⟩

omit [Fintype α] [Fintype β] in
theorem turnInputs_inverse (B : Inputs R α β c) :
    turnInputs p.symm (turnInputs p B) = B :=
  funext fun i => turn_inverse p (B i)

theorem turnTotal_inverse (T : Total R α β c) :
    turnTotal p.symm (turnTotal p T) = T :=
  total_ext (turnInputs_inverse p T.1) (turn_inverse p T.2.1)
    (fun i => turn_inverse p (T.2.2 i).val)

theorem turnInputs_natural (φ : R →+* S) (B : Inputs R α β c) :
    mapInputs φ (turnInputs p B) = turnInputs p (mapInputs φ B) :=
  funext fun i => turn_natural p φ (B i)

theorem turnTotal_natural (φ : R →+* S) (T : Total R α β c) :
    mapTotal φ (turnTotal p T) = turnTotal p (mapTotal φ T) :=
  total_ext (turnInputs_natural p φ T.1) (turn_natural p φ T.2.1)
    (fun i => turn_natural p φ (T.2.2 i).val)

end Schubert.Reindex
