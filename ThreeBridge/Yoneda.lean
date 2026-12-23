module

public import ThreeBridge.Graph

/-!
# Uniqueness of the algebra of the whole incidence fiber

Applying the two natural identifications to the identity maps on their
coordinate algebras constructs mutually inverse algebra maps. We can
test with the nonreduced algebras themselves.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


universe u
variable {L B C : Type u} [Field L] [CommRing B] [CommRing C] [Algebra L B] [Algebra L C]
  [Algebra.FiniteType L B] [Algebra.FiniteType L C]

/-- Two finite-type algebras representing the same functor, with its
transition maps on all finite-type coefficient algebras. -/
def algebraOfPoints
    (e : ∀ A : Type u, [CommRing A] → [Algebra L A] → [Algebra.FiniteType L A] →
      (C →ₐ[L] A) ≃ (B →ₐ[L] A))
    (he : ∀ {A D : Type u} [CommRing A] [CommRing D] [Algebra L A] [Algebra L D]
      [Algebra.FiniteType L A] [Algebra.FiniteType L D] (x : C →ₐ[L] A) (y : A →ₐ[L] D),
        e D (y.comp x) = y.comp (e A x)) : C ≃ₐ[L] B := by
  let f := (e B).symm (AlgHom.id L B)
  let g := e C (AlgHom.id L C)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · have h := he (AlgHom.id L C) f
    rw [AlgHom.comp_id, show e B f = AlgHom.id L B from (e B).apply_symm_apply _] at h
    exact h.symm
  · apply (e C).injective
    rw [he, show e B f = AlgHom.id L B from (e B).apply_symm_apply _, AlgHom.comp_id]

variable {I J : Type} {V S τ : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  [Fintype J] [DecidableEq J] [Fintype S] {H : Submodule L V}
  (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)
  (U : τ → Submodule L V) (r : τ → ℕ)

/-- Representing the unmarked solutions. The coefficient algebra B can
be the full geometric special fiber of a finite morphism. -/
structure Represents (B : Type u) [CommRing B] [Algebra L B] where
  planes : ∀ A : Type u, [CommRing A] → [Algebra L A] → [Algebra.FiniteType L A] →
    (B →ₐ[L] A) ≃ Incidence p q c U r A
  naturality : ∀ {A D : Type u} [CommRing A] [CommRing D] [Algebra L A] [Algebra L D]
    [Algebra.FiniteType L A] [Algebra.FiniteType L D] (x : B →ₐ[L] A) (y : A →ₐ[L] D),
      (planes D (y.comp x)).val = Submodule.span D ((fun v : J ⊕ S → A ↦ y ∘ v) ''
        ((planes A x).val : Set (J ⊕ S → A)))


variable [IsAlgClosed L]

/-- This identifies the entire algebra, not only a quotient visible
on a neighborhood of one ramified solution. -/
def chartAlgebra [Fintype I] (b : Basis I L (Dual L V))
    (hc : ∀ P : Submodule L V, finrank L P = Fintype.card J →
      (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) → Disjoint P (LinearMap.ker p.p))
    (h : Represents p q c U r B) : RingOf b c p.p U r ≃ₐ[L] B := by
  let e (A : Type u) [CommRing A] [Algebra L A] [Algebra.FiniteType L A] :=
    (allPlanes p q c U r b hc A).trans (h.planes A).symm
  refine algebraOfPoints e ?_
  intro A D _ _ _ _ _ _ x y
  apply (h.planes D).injective
  apply Subtype.ext
  have he (A : Type u) [CommRing A] [Algebra L A] [Algebra.FiniteType L A]
      (z : RingOf b c p.p U r →ₐ[L] A) :
      h.planes A (e A z) = allPlanes p q c U r b hc A z :=
    (h.planes A).apply_symm_apply _
  rw [he, h.naturality, he]
  exact allPlanes_natural p q c U r hc b x y

end ThreePlane.Bridge
