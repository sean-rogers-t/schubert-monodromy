module

public import Schubert.PlaneGlueLocal

@[expose] public section

/-! # Descending compatible local subspaces

Intersect the coordinatewise inverse images. For the converse inclusion
on a fixed chart, lift a vector after clearing its denominators. On
each other chart its failure to belong to the local plane is killed by
a power of the first chart element. A common power gives a global vector.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent

universe u
variable {R : Type u} [CommRing R] {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
  {J : Type*} (f : J → R) (P : ∀ j, Plane (Localization.Away (f j)) α β n)

abbrev principalMap (r : R) := algebraMap R (Localization.Away r)

omit [Fintype α] [Fintype β] in
private theorem zero_image (r : R) :
    mapAmbient (α:=α) (β:=β) (principalMap r) 0 = 0 :=
  Prod.ext (funext fun _ => (principalMap r).map_zero) (funext fun _ => (principalMap r).map_zero)

def gluedSubmodule : Submodule R ((α → R) × (β → R)) where
  carrier := {x | ∀ j, mapAmbient (principalMap (f j)) x ∈ (P j).toSubmodule}
  zero_mem' j := by rw [zero_image]; exact (P j).toSubmodule.zero_mem
  add_mem' := by
    intro x y hx hy j
    have eq : mapAmbient (principalMap (f j)) (x+y) =
        mapAmbient (principalMap (f j)) x + mapAmbient (principalMap (f j)) y :=
      Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
    rw [eq]
    exact (P j).toSubmodule.add_mem (hx j) (hy j)
  smul_mem' := by
    intro a x hx j
    rw [smul_image]
    exact (P j).toSubmodule.smul_mem _ (hx j)

variable (compat : ∀ i j (S : Type u) [CommRing S]
    (a : Localization.Away (f i) →+* S) (b : Localization.Away (f j) →+* S),
    a.comp (algebraMap R _) = b.comp (algebraMap R _) → mapPlane a (P i) = mapPlane b (P j))

include compat in
private theorem on_overlap (i j : J) (v : (α → R) × (β → R))
    (h : mapAmbient (principalMap (f i)) v ∈ (P i).toSubmodule) :
    ∃ k, mapAmbient (principalMap (f j)) (f i ^ k • v) ∈ (P j).toSubmodule := by
  let t := principalMap (f j) (f i)
  let b := principalMap t
  have hb : IsUnit ((b.comp (principalMap (f j))) (f i)) :=
    IsLocalization.Away.algebraMap_isUnit t
  let a := IsLocalization.Away.lift (S:=Localization.Away (f i)) (f i)
    (g:=b.comp (principalMap (f j))) hb
  have he : a.comp (principalMap (f i)) = b.comp (principalMap (f j)) := IsLocalization.Away.lift_comp (f i) hb
  have lift : mapAmbient b (mapAmbient (principalMap (f j)) v) ∈ (mapPlane b (P j)).toSubmodule := by
    change mapAmbient (b.comp (principalMap (f j))) v ∈ _
    rw [← compat i j _ a b he,← he]
    exact Submodule.subset_span ⟨_,h,rfl⟩
  obtain ⟨k,hk⟩ := clear_member t (P j) _ lift
  exact ⟨k,by rw [smul_image,map_pow];exact hk⟩

variable [Finite J]
include compat

theorem gluedSubmodule_localize (i : J) :
    Submodule.span (Localization.Away (f i))
      (mapAmbient (α:=α) (β:=β) (principalMap (f i)) '' (gluedSubmodule f P : Set _)) =
        (P i).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact hv i
  intro x hx
  obtain ⟨k,v,hv⟩ := clear_vector (f i) x
  have hi : mapAmbient (principalMap (f i)) v ∈ (P i).toSubmodule := by
    rw [show principalMap (f i) = algebraMap R (Localization.Away (f i)) from rfl,hv]
    exact (P i).toSubmodule.smul_mem _ hx
  obtain ⟨N,hN⟩ := common_pow
    (fun j n => mapAmbient (principalMap (f j)) (f i ^ n • v) ∈ (P j).toSubmodule)
    (fun j => on_overlap f P compat i j v hi)
    (fun j n d h => by
      rw [pow_add,mul_smul,smul_image]
      exact (P j).toSubmodule.smul_mem _ h)
  let T := Submodule.span (Localization.Away (f i))
    (mapAmbient (α:=α) (β:=β) (principalMap (f i)) '' (gluedSubmodule f P : Set _))
  have lifted : mapAmbient (principalMap (f i)) (f i ^ N • v) ∈ T :=
    Submodule.subset_span ⟨_,hN,rfl⟩
  rw [smul_image,map_pow,show principalMap (f i) = algebraMap R (Localization.Away (f i)) from rfl,
    hv,smul_smul,←pow_add] at lifted
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp
    (IsLocalization.Away.algebraMap_pow_isUnit (S:=Localization.Away (f i)) (f i) (N+k))
  simpa only [smul_smul,hz,one_smul] using T.smul_mem z lifted

end Schubert.Atlas
