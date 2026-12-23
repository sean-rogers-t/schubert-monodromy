module

public import ThreeGlobal.Free
public import ThreeGlobal.Symmetry

/-!
# Galois monodromy from a condition on the base alone

Transitivity on the generic fiber is proved. Every inertia at a
height-one point acts trivially or by one transposition. Full symmetry
follows under the stated field-theoretic hypothesis.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)

include shape hk positive

theorem transitive
    (u v : GeoPoints (schubertMap K n m a) (Generic K ι n)) :
    ∃ σ, incidenceAction K n m a σ u = v := by
  let e := fieldLifts (generic_rows K n m a) shape.size
  obtain ⟨σ,hσ⟩ := global_transitive shape hk positive (e u) (e v)
  exact ⟨σ,e.injective ((incidence_equivariant K a shape.size σ u).trans hσ)⟩

theorem symmetric_of_density
    (density : DenseInertia (CellRing K ι n) (CellField K ι n) (Generic K ι n)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_interpolation shape hk positive (global_transitive shape hk positive) density

end ThreePlane.Place
