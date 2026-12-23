module

public import ThreeBridge.Grass
public import ThreeBridge.Ambient

/-!
# Restricting the Grassmannian description to incidence equations

Once the equations on an atlas plane are identified with the ambient
determinantal tests, they cut out exactly the specified submodules over
every finite-type coefficient algebra.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Grass

open Module Schubert.Descent ThreePlane.Affine ThreePlane.Bridge ThreePlane.Frame

variable {L ι : Type*} [Field L] [IsAlgClosed L] {n k m : ℕ}
    (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (hn : n = k + m)
    (A : Type*) [CommRing A] [Algebra L A] [Algebra.FiniteType L A]
    (Q : Plane A (Fin n) (Fin 0) m → Prop)
    (hQ : ∀ P, Q P ↔ AmbientCuts (Solution.subspaces g a m) (Solution.bound k) (raw P))

include hn hQ in
/-- The equivalence preserves the underlying embedded plane. -/
def ambientEquiv : {P : Plane A (Fin n) (Fin 0) m // Q P} ≃ Ambient g a m A := by
  refine Equiv.ofBijective (fun P ↦ ⟨raw P.val, raw_split P.val, raw_rank hn P.val,
    (hQ P.val).mp P.property⟩) ⟨?_, ?_⟩
  · intro P P' he
    exact Subtype.ext (raw_injective (congrArg Subtype.val he))
  · intro W
    obtain ⟨P, hp⟩ := (raw_iff L hn W.val).mpr ⟨W.property.1, W.property.2.1⟩
    have hq : Q P := (hQ P).mpr (by rw [hp]; exact W.property.2.2)
    exact ⟨⟨P, hq⟩, Subtype.ext hp⟩

theorem ambientEquiv_apply (P : {P : Plane A (Fin n) (Fin 0) m // Q P}) :
    (ambientEquiv g a hn A Q hQ P).val = raw P.val := rfl

end ThreePlane.Grass
