module

public import ThreeBridge.Ambient

/-!
# Incidence by a fixed array of rows

For every Schubert step, use n rows over the coefficient ring. The tests
include every choice of rows and all vectors of the summand. Zero rows
allow different steps to use different numbers of generators.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L A ι : Type*} [Field L] [CommRing A] {n k m : ℕ}

def rowRead (v : Fin n → A) : (Fin n → A) →ₗ[A] A :=
  ∑ i, v i • (LinearMap.proj i : (Fin n → A) →ₗ[A] A)

def RowCuts (M : (ι × Fin k) → Fin n → Fin n → A) (W : Submodule A (Fin n → A)) : Prop :=
  ∀ z, ∀ i : Fin (Solution.bound k z + 1) → Fin n, ∀ x : Fin (Solution.bound k z + 1) → W,
    (Matrix.of fun a b => rowRead (M z (i a)) (x b)).det = 0

theorem rowRead_apply (v x : Fin n → A) : rowRead v x = ∑ i, v i * x i := by
  simp [rowRead, LinearMap.sum_apply]

end ThreePlane.Bridge

