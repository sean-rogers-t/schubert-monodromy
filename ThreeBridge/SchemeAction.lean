module

public import ThreeBridge.Points
public import ThreeBridge.Transitive

/-!
The generic Galois permutations on the incidence morphisms, prior to
identifying them with subspaces.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open Cover AlgebraicGeometry ThreePlane.Trait MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {k n m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

theorem incidence_equivariant (K : Type) [Field K] (a : ι → Fin k → ℕ) (hn : n = k + m)
    (σ : AlgebraicClosure (CellField K ι n) ≃ₐ[CellField K ι n] AlgebraicClosure (CellField K ι n))
    (y : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :
    fieldLifts (generic_rows K n m a) hn (incidenceAction K n m a σ y) =
      geometricAction K n m a σ (fieldLifts (generic_rows K n m a) hn y) :=
  equivariant_lifts (CellField K ι n) (generic_rows K n m a) hn
    (fixedEntries_geometricCell K ι n) σ y

variable [CharZero K] [Fintype ι] (shape : Shape a n m)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1) (hk : k ≤ 3)

include shape positive ht hk

theorem incidence_transitive
    (u v : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :
    ∃ σ, incidenceAction K n m a σ u = v := by
  let e := fieldLifts (generic_rows K n m a) shape.size
  obtain ⟨σ,hσ⟩ := geometricAction_transitive shape hk positive ht (e u) (e v)
  exact ⟨σ,e.injective ((incidence_equivariant K a shape.size σ u).trans hσ)⟩


theorem scheme_monodromy [IsAlgClosed L]
    (hb : Branch (schubertMap K n m a)
      (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) :
    HasSwap (incidenceAction K n m a) ∧
      (Twice (incidenceAction K n m a) → Function.Surjective (incidenceAction K n m a)) := by
  let e := fieldLifts (generic_rows K n m a) shape.size
  have he := incidence_equivariant K a shape.size
  have h := HasSwap.transfer e.symm (equivariant_symm e he)
    (incidence_monodromy shape positive ht hk hb).1
  have := e.finite_iff.mpr (geometric_cell_finite K shape).1
  exact ⟨h,fun t => Cover.symmetric _ t h⟩

end ThreePlane.Bridge
