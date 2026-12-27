module

public import ThreeGlobal.RealizePlanes

/-!
# Projected Schubert problems in the generic shear model

Allow an arbitrary system of lower bounds on intersections with
projected spans. Each stabilizing transformation permutes every
finite fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv ThreePlane.Frame Submodule Module

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K L F ι κ Y J : Type} [Field K] [Field L] [Field F] [Algebra F L] {d : ℕ}
  {w : ParameterRing K ι κ d →+* L} {A M : Submodule K (Vector K d)}
  {steps : ι → J → Set κ} {lower : ι → J → ℕ} {k : ℕ}

structure Projected (w : ParameterRing K ι κ d →+* L) (A M : Submodule K (Vector K d))
    (steps : ι → J → Set κ) (lower : ι → J → ℕ) (k : ℕ)
    (D : Submodule L (Vector L d)) : Prop where
  le : D ≤ planeOver (constants w) M
  dim : finrank L D = k
  rows : ∀ i j, lower i j ≤ finrank L ↥(D ⊓ overProjection w A M i (steps i j))

abbrev ProjectedSet (w : ParameterRing K ι κ d →+* L) (A M : Submodule K (Vector K d))
    (steps : ι → J → Set κ) (lower : ι → J → ℕ) (k : ℕ) :=
  {D // Projected w A M steps lower k D}

theorem Projected.conjugate {D : Submodule L (Vector L d)} (h : Projected w A M steps lower k D)
    (σ : L ≃ₐ[F] L) (hc : ∀ c, σ (constants w c) = constants w c)
    (fixed : ∀ i s, conjugatePlane σ (overProjection w A M i s) = overProjection w A M i s) :
    Projected w A M steps lower k (conjugatePlane σ D) := by
  refine ⟨?_,(conjugatePlane_finrank σ D).trans h.dim,fun i j => ?_⟩
  · rw [← conjugate_over (constants w) M σ hc]
    exact map_mono h.le
  rw [← fixed i (steps i j),← conjugatePlane_inf,conjugatePlane_finrank]
  exact h.rows i j

abbrev Pivot (d : ℕ) := Finset (Fin d) × Fin d × Fin d

def observe (e : Y ≃ ProjectedSet w A M steps lower k) (y : Y) (j : Pivot d) :=
  pivotColumn (e y).val j.1 j.2.1 j.2.2

theorem observe_injective (e : Y ≃ ProjectedSet w A M steps lower k) :
    Function.Injective (observe e) := by
  intro y z h
  exact e.injective (Subtype.ext (eq_of_pivotColumn_eq (fun s j i => congrFun h (s,j,i))))

theorem reads_of_conjugate (e : Y ≃ ProjectedSet w A M steps lower k)
    (σ : L ≃ₐ[F] L) {r : Perm Y}
    (move : ∀ y, (e (r y)).val = conjugatePlane σ (e y).val) :
    Reads (observe e) σ.toRingEquiv r := by
  intro y j
  unfold observe
  rw [move,pivotColumn_conjugate]
  rfl

theorem reads_exists [Finite Y] (e : Y ≃ ProjectedSet w A M steps lower k)
    (σ : L ≃ₐ[F] L) (hc : ∀ c, σ (constants w c) = constants w c)
    (fixed : ∀ i s, conjugatePlane σ (overProjection w A M i s) = overProjection w A M i s) :
    ∃ r, Reads (observe e) σ.toRingEquiv r := by
  let f (y : Y) := e.symm ⟨_,(e y).property.conjugate σ hc fixed⟩
  have hf (y : Y) : (e (f y)).val = conjugatePlane σ (e y).val := by
    unfold f
    rw [e.apply_symm_apply]
  have inj : Function.Injective f := by
    intro y z h
    apply observe_injective e
    funext j
    apply σ.injective
    unfold observe
    rw [← pivotColumn_conjugate,← pivotColumn_conjugate,← hf,← hf,h]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,reads_of_conjugate e σ hf⟩

end ThreePlane.Exchange.Realize
