module

public import ThreeBridge.ActionCell
public import ThreeGlobal.DualField

/-!
# Transport of flag solutions and permutation actions

The change of coefficients can move the entries of a generic flag.
It sends solutions to solutions for the transformed flag. On Galois
elements we retain the conjugation supplied by the field lift.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Duality

open Module ThreePlane.Frame

section Coefficients

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    {k m n : ℕ} {a : ι → Fin k → ℕ} {g h : ι → Frame L (Fin n)}

/-- Acting on every entry of a lower unitriangular frame preserves the
fixed diagonal and zero entries. -/
theorem cell_map (e : L ≃ₐ[K] L) (y : ι × Fin n × Fin n → L) (i : ι) (j r : Fin n) :
    e (cellFrame y i j r) = cellFrame (fun z => e (y z)) i j r := by
  rw [cellFrame, cellFrame, basisOfColumns_coe, basisOfColumns_coe, lower, lower]
  split
  · rfl
  split
  · exact map_one e
  · exact map_zero e

theorem change_solution (e : L ≃ₐ[K] L) (he : ∀ i j r, e (g i j r) = h i j r)
    {P : Submodule L (Fin n → L)} (hp : Solution g a m P) :
    Solution h a m (conjugatePlane e P) := by
  have ht (i : ι) (t : ℕ) : conjugatePlane e (flag (g i) t) = flag (h i) t := by
    have hv : (fun j => (conjugateVec e).toLinearMap (g i j)) = h i :=
      funext fun j => funext fun r => he i j r
    unfold conjugatePlane flag step
    rw [Submodule.map_span, Set.image_image, hv]
  refine ⟨(conjugatePlane_finrank e P).trans hp.1, fun i j => ?_⟩
  unfold steps
  rw [← ht, ← conjugatePlane_inf, conjugatePlane_finrank]
  exact hp.2 i j

def changePlanes (e : L ≃ₐ[K] L) (he : ∀ i j r, e (g i j r) = h i j r)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    ↥(solutions g a m) ≃ ↥(solutions h a m) where
  toFun P := ⟨_, change_solution e he P.property⟩
  invFun P := ⟨_, change_solution e.symm
    (fun i j r => by rw [← he, e.symm_apply_apply]) P.property⟩
  left_inv P := Subtype.ext (by
    change conjugatePlane e.symm (conjugatePlane e P.val) = _
    rw [← conjugatePlane_mul, show e.symm * e = 1 from inv_mul_cancel e, conjugatePlane_one])
  right_inv P := Subtype.ext (by
    change conjugatePlane e (conjugatePlane e.symm P.val) = _
    rw [← conjugatePlane_mul, show e * e.symm = 1 from mul_inv_cancel e, conjugatePlane_one])

variable {F : Type*} [Field F] [Algebra F L]

/-- The two group actions are intertwined by entrywise change of scalars,
provided the field automorphisms are conjugated at the same time. -/
theorem change_conjugate (e : L ≃ₐ[K] L) (σ τ : L ≃ₐ[F] L)
    (compat : ∀ x, τ (e x) = e (σ x)) (P : Submodule L (Fin n → L)) :
    conjugatePlane e (conjugatePlane σ P) = conjugatePlane τ (conjugatePlane e P) := by
  have inv (x : L) : σ.symm (e.symm x) = e.symm (τ.symm x) := by
    apply e.injective
    apply τ.injective
    rw [compat, σ.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, τ.apply_symm_apply]
  ext y
  simp only [mem_conjugatePlane, inv]

end Coefficients

section Action

variable {G X Y : Type*} [Group G]
    {ρ : G →* Equiv.Perm X} {τ : G →* Equiv.Perm Y}

/-- Coordinate change acts on the source group as well as on the sheets. -/
theorem surjective_iff (e : X ≃ Y) (ψ : G ≃* G)
    (he : ∀ σ x, e (ρ σ x) = τ (ψ σ) (e x)) :
    Function.Surjective ρ ↔ Function.Surjective τ := by
  constructor
  · intro h p
    obtain ⟨σ, hσ⟩ := h (e.symm.permCongr p)
    refine ⟨ψ σ, Equiv.Perm.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, hσ, Equiv.permCongr_apply, Equiv.apply_symm_apply]
    rfl
  · intro h p
    obtain ⟨σ, hσ⟩ := h (e.permCongr p)
    refine ⟨ψ.symm σ, Equiv.Perm.ext fun x => e.injective ?_⟩
    rw [he, ψ.apply_symm_apply, hσ, Equiv.permCongr_apply, Equiv.symm_apply_apply]

end Action

end ThreePlane.Duality
