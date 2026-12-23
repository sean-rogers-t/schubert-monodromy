module

public import ThreeBridge.Universal

/-!
# The functor of the geometric fiber is represented by a single graph

This statement precedes any assumption of normality or integrality.
It gives a natural isomorphism on all finite-type test rings directly
from the defining equations of the universal closed subscheme.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open AlgebraicGeometry CategoryTheory ThreePlane.Trait
variable {R L ι : Type} [CommRing R] [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {y : Spec ↧L ⟶ Spec ↧R}
    {H : Submodule L (Fin n → L)}

variable (hy : AtFlags M y g a m) (hn : n = k + m) (h : Solution g a m H)
    (p : Retraction H) (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker p.p))

def graphLifts (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (p : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker p.p))
    (A : Type) [CommRing A] [Algebra L A] [Algebra.FiniteType L A] :
    (Solution.ringAt p g a m →ₐ[L] A) ≃ FiberLift (projection M m) y A :=
  ((allPlanes p (finBasis L p.p.ker) (finBasis L H)
      (Solution.subspaces g a m) (Solution.bound k)
      (finBasis L (Dual L (Fin n → L))) (common_for_ranks h p hl) A).trans
    (incidenceEquivAmbient h p (finBasis L p.p.ker) (finBasis L H) A)).trans
      (allLifts hy hn A).symm

variable {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Algebra.FiniteType L A] [Algebra.FiniteType L B]

theorem graphLifts_equation (x : Solution.ringAt p g a m →ₐ[L] A) :
    allLifts hy hn A (graphLifts hy hn h p hl A x) =
      incidenceEquivAmbient h p (finBasis L p.p.ker) (finBasis L H) A
        (allPlanes p (finBasis L p.p.ker) (finBasis L H)
          (Solution.subspaces g a m) (Solution.bound k)
          (finBasis L (Dual L (Fin n → L))) (common_for_ranks h p hl) A x) :=
  Equiv.apply_symm_apply _ _

theorem graphLifts_natural (x : Solution.ringAt p g a m →ₐ[L] A) (t : A →ₐ[L] B) :
    graphLifts hy hn h p hl B (t.comp x) =
      FiberLift.map t (graphLifts hy hn h p hl A x) := by
  apply (allLifts hy hn B).injective
  apply Subtype.ext
  rw [allLifts_natural, graphLifts_equation, graphLifts_equation]
  apply (incidenceEquivAmbient_natural h p _ _ _ _ t).mp
  exact allPlanes_natural p _ _ _ _ (common_for_ranks h p hl) _ x t

/-- The graph algebra represents the full relative fiber, without any
chart conditions on the right hand side. The naturality includes, in
particular, reductions from dual numbers and all higher thickenings. -/
theorem exists_graph_for_fiber (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (fin : (solutions g a m).Finite) :
    ∃ p : Retraction H,
      ∃ e : ∀ A : Type, [CommRing A] → [Algebra L A] → [Algebra.FiniteType L A] →
          (Solution.ringAt p g a m →ₐ[L] A) ≃ FiberLift (projection M m) y A,
        ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
          [Algebra.FiniteType L A] [Algebra.FiniteType L B]
          (x : Solution.ringAt p g a m →ₐ[L] A) (t : A →ₐ[L] B),
          e B (t.comp x) = FiberLift.map t (e A x) := by
  obtain ⟨p, hp⟩ := h.common_retraction_of_finite fin
  exact ⟨p, graphLifts hy hn h p hp, fun x t => graphLifts_natural hy hn h p hp x t⟩

end ThreePlane.Bridge
