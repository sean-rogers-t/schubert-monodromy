module

public import Schubert.GlobalIntersection

@[expose] public section

/-! # The closed condition that a quotient kill a family of relations

For a presentation of a module, the relations form a possibly infinitely
generated submodule of a finite free module. A quotient of the free module
descends precisely when the images of all the relations vanish. We use
coordinates of a split projection with kernel the given plane. The kernel
test and base change proof allow all ring maps and all relation submodules.
-/

noncomputable section
namespace Schubert.Atlas
open Descent Global

variable {R A B C α β : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Fintype α] [Fintype β] {n : ℕ}
  (L : Submodule R ((α → R) × (β → R))) (φ : R →+* A) (P : Plane A α β n)

def relationIdeal : Ideal A :=
  Ideal.span {r | ∃ x ∈ L, ∃ j : α ⊕ β,
    let v := residualProj P (mapAmbient φ x)
    Sum.elim v.1 v.2 j = r}

theorem relationIdeal_iff (ψ : A →+* B) :
    relationIdeal L φ P ≤ RingHom.ker ψ ↔
      ∀ x : (α → R) × (β → R), x ∈ L →
        mapAmbient (ψ.comp φ) x ∈ (mapPlane ψ P).toSubmodule := by
  rw [relationIdeal,Ideal.span_le]
  have test (x : (α → R) × (β → R)) :
      mapAmbient (ψ.comp φ) x ∈ (mapPlane ψ P).toSubmodule ↔
        mapAmbient ψ (residualProj P (mapAmbient φ x)) = 0 := by
    change mapAmbient ψ (mapAmbient φ x) ∈ _ ↔ _
    rw [← ker_mapEnd_residualProj,LinearMap.mem_ker,mapEnd_apply]
  constructor
  · intro h x hx
    apply (test x).mpr
    exact Prod.ext (funext fun i => h ⟨x,hx,.inl i,rfl⟩)
      (funext fun j => h ⟨x,hx,.inr j,rfl⟩)
  · rintro h _ ⟨x,hx,j,rfl⟩
    have eq := (test x).mp (h x hx)
    cases j with
    | inl i => exact congrArg (fun v => v.1 i) eq
    | inr i => exact congrArg (fun v => v.2 i) eq

theorem relationIdeal_eq_bot :
    relationIdeal L φ P = ⊥ ↔ ∀ x : (α → R) × (β → R), x ∈ L →
      mapAmbient φ x ∈ P.toSubmodule := by
  have k : RingHom.ker (RingHom.id A) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  simpa only [k,le_bot_iff,mapPlane_id,RingHom.id_comp] using
    relationIdeal_iff L φ P (RingHom.id A)

theorem relationIdeal_map_iff (ψ : A →+* B) (χ : B →+* C) :
    Ideal.map ψ (relationIdeal L φ P) ≤ RingHom.ker χ ↔
      relationIdeal L (ψ.comp φ) (mapPlane ψ P) ≤ RingHom.ker χ := by
  rw [Ideal.map_le_iff_le_comap,show Ideal.comap ψ (RingHom.ker χ) =
    RingHom.ker (χ.comp ψ) from rfl,relationIdeal_iff,relationIdeal_iff,mapPlane_comp]
  rfl

/-- Equality of ideals after any change of coefficients, including
quotients by nilpotent ideals. -/
theorem relationIdeal_map (ψ : A →+* B) :
    Ideal.map ψ (relationIdeal L φ P) = relationIdeal L (ψ.comp φ) (mapPlane ψ P) := by
  have cmp (I : Ideal B) := relationIdeal_map_iff L φ P ψ (Ideal.Quotient.mk I)
  simp only [Ideal.mk_ker] at cmp
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

end Schubert.Atlas
