module

public import ThreeBridge.Yoneda
public import ThreeBridge.Scheme
public import ThreeBridge.TraitPoints

/-!
# Whole special algebra at a common graph projection

A lift to the relative closed scheme is equivalent to an unmarked
plane in the graph coordinates. Uniqueness of the representing algebra
then identifies the graph ring and the entire special algebra.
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

/-- The universal property of the fiber. -/
structure FiberAlgebra (M : ArrayRows ι k n R) (m : ℕ) (y : Spec ↧L ⟶ Spec ↧R)
    (B : Type) [CommRing B] [Algebra L B] where
  lifts : ∀ A : Type, [CommRing A] → [Algebra L A] →
    (B →ₐ[L] A) ≃ FiberLift (projection M m) y A
  naturality : ∀ {A D : Type} [CommRing A] [CommRing D] [Algebra L A] [Algebra L D]
    (x : B →ₐ[L] A) (t : A →ₐ[L] D), lifts D (t.comp x) = FiberLift.map t (lifts A x)

variable {B : Type} [CommRing B] [Algebra L B]
    (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (p : Retraction H)

def toRepresentation (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (p : Retraction H) (T : FiberAlgebra M m y B) :
    Represents p (finBasis L p.p.ker) (finBasis L H)
      (Solution.subspaces g a m) (Solution.bound k) B where
  planes A _ _ _ :=
    ((T.lifts A).trans (allLifts hy hn A)).trans
      (incidenceEquivAmbient h p (finBasis L p.p.ker) (finBasis L H) A).symm
  naturality := by
    intro A D _ _ _ _ _ _ x t
    apply (incidenceEquivAmbient_symm_natural h p (finBasis L p.p.ker) (finBasis L H)
      (allLifts hy hn A (T.lifts A x)) (allLifts hy hn D (T.lifts D (t.comp x))) t).mpr
    rw [T.naturality, allLifts_natural]

omit [IsAlgClosed L] in
theorem common_for_ranks
    (h : Solution g a m H) (p : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker p.p))
    (P : Submodule L (Fin n → L)) (hd : finrank L P = Fintype.card (Fin (finrank L H)))
    (hr : ∀ i, finrank L (P.map (Solution.subspaces g a m i).mkQ) ≤ Solution.bound k i) :
    Disjoint P (LinearMap.ker p.p) := by
  have hdim : finrank L P = k := hd.trans ((Fintype.card_fin _).trans h.1)
  apply hl
  refine ⟨hdim, ?_⟩
  intro i j
  have hs : finrank L (P.map (steps g a m i j).mkQ) ≤ k - (j.val + 1) := hr (i,j)
  have he := residue_rank P (steps g a m i j)
  omega

/-- The comparison of unreduced rings. The isomorphism uses every
solution, and no local-ring comparison hypothesis. -/
def fullAlgebra [Algebra.FiniteType L B]
    (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (p : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker p.p))
    (T : FiberAlgebra M m y B) :
    Solution.ringAt p g a m ≃ₐ[L] B :=
  chartAlgebra p (finBasis L p.p.ker) (finBasis L H)
    (Solution.subspaces g a m) (Solution.bound k)
    (finBasis L (Dual L (Fin n → L))) (common_for_ranks h p hl) (toRepresentation hy hn h p T)

open scoped TensorProduct

variable {S : Type} [CommRing S] {b : Spec ↧R} [Algebra (Ring b) S] [Algebra (Ring b) L]

def specialAlgebra (C : Chart (projection M m) b S) (L : Type)
    [Field L] [Algebra (Ring b) L] :
    FiberAlgebra M m (point b L) (L ⊗[Ring b] S) where
  lifts := C.fiberLifts L
  naturality x t := C.fiberLifts_comp t x

end ThreePlane.Bridge
