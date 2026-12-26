module

public import ThreeGlobal.Definition
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
import all Schubert.InertiaOrbit

/-!
# Lifting residue-preserving automorphisms

We keep a single place on the full integral closure. At each finite stage
the sum over a restricted subgroup separates residue maps, even when the
restrictions have repeated values after reduction. Compactness makes the
resulting finite agreements simultaneous.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place
open scoped Pointwise

variable {R F E Ω : Type} [CommRing R] [Field F] [Field E] [Field Ω]
  [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]

/-- Apply a field automorphism to an integral element. -/
def onIntegral (σ : E ≃ₐ[F] E) : integralClosure R E →ₐ[R] integralClosure R E :=
  (σ.toAlgHom.restrictScalars R).mapIntegralClosure

@[simp] theorem coe_onIntegral (σ : E ≃ₐ[F] E) (x : integralClosure R E) :
    (onIntegral σ x : E) = σ x := rfl

variable [CharZero Ω] [IsGalois F E]

private theorem finite_orbit_agreement (H : Subgroup (E ≃ₐ[F] E))
    (f g : integralClosure R E →+* Ω)
    (eq : ∀ x : integralClosure R E, (∀ h ∈ H, h (x : E) = x) → f x = g x)
    (s : Finset (integralClosure R E)) :
    ∃ h ∈ H, ∀ x ∈ s, f x = g (onIntegral h x) := by
  classical
  let T : Set E := Subtype.val '' (s : Set (integralClosure R E))
  have : Finite T := s.finite_toSet.image _
  let M := FiniteGaloisIntermediateField.adjoin F T
  let ρ : (E ≃ₐ[F] E) →* (M ≃ₐ[F] M) := AlgEquiv.restrictNormalHom M
  let J := H.map ρ
  let := Fintype.ofFinite J
  have pick : ∀ j : J, ∃ h ∈ H, ρ h = j.val := fun j => j.property
  choose r hr he using pick
  let A := (integralClosure R E).toSubring ⊓ M.toIntermediateField.toSubalgebra.toSubring
  let inc : A →+* integralClosure R E :=
    A.subtype.codRestrict (integralClosure R E).toSubring (fun x => x.property.1)
  let b (j : J) : A →+* integralClosure R E :=
    (onIntegral (R := R) (r j)).toRingHom.comp inc
  have res (σ : E ≃ₐ[F] E) (x : M) : (ρ σ x : E) = σ x :=
    AlgEquiv.restrictNormalHom_apply M.toIntermediateField σ x
  have eval (j : J) (x : A) :
      (b j x : E) = (j.val (⟨x.val, x.property.2⟩ : M) : E) := by
    rw [← he j, res]
    rfl
  have fixed (x : A) (σ : E ≃ₐ[F] E) (hσ : σ ∈ H) :
      σ ((∑ j : J, b j x : integralClosure R E) : E) =
        ((∑ j : J, b j x : integralClosure R E) : E) := by
    let t : J := ⟨ρ σ, σ, hσ, rfl⟩
    change σ ((integralClosure R E).val (∑ j : J, b j x)) =
      (integralClosure R E).val (∑ j : J, b j x)
    rw [map_sum, map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft t) (fun j : J => (b j x : E)))
    apply Finset.sum_congr rfl
    intro j _
    change σ (b j x : E) = (b (t * j) x : E)
    rw [eval, eval]
    exact (res σ (j.val (⟨x.val, x.property.2⟩ : M))).symm
  let w (φ : integralClosure R E →+* Ω) (j : J) : A →* Ω :=
    (φ.comp (b j)).toMonoidHom
  obtain ⟨j,hj⟩ := Schubert.Inertia.orbit_sum (w f) (w g) (by
    intro x
    change ∑ j : J, f (b j x) = ∑ j : J, g (b j x)
    rw [← map_sum, ← map_sum]
    exact eq _ (fixed x))
  refine ⟨r j, hr j, fun x hx => ?_⟩
  let a : A := ⟨x.val, x.property,
    FiniteGaloisIntermediateField.subset_adjoin F T ⟨x,hx,rfl⟩⟩
  have one : b 1 a = x := Subtype.ext (eval 1 a)
  have e := hj a
  change f (b 1 a) = g (onIntegral (r j) x) at e
  rwa [one] at e

/-- Two reductions agreeing on the integral elements of a fixed field
belong to the same orbit under the corresponding closed subgroup.
In particular, the same automorphism works on *all* integral elements. -/
theorem absolute_orbit (H : Subgroup (E ≃ₐ[F] E)) (hH : IsClosed (H : Set (E ≃ₐ[F] E)))
    (f g : integralClosure R E →+* Ω)
    (eq : ∀ x : integralClosure R E, (∀ h ∈ H, h (x : E) = x) → f x = g x) :
    ∃ h ∈ H, ∀ x, f x = g (onIntegral h x) := by
  let U (x : integralClosure R E) := {σ : E ≃ₐ[F] E | f x = g (onIntegral σ x)}
  have closed (x : integralClosure R E) : IsClosed (U x) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun σ hσ => ?_
    have op := (stabilizer_isOpen_of_isIntegral (K := F) (x : E)).smul σ
    apply Filter.mem_of_superset (op.mem_nhds ?_)
    · intro τ hτ
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hτ
      have same : onIntegral τ x = onIntegral σ x := by
        apply Subtype.ext
        change σ.symm (τ x) = x at hτ
        exact σ.symm_apply_eq.mp hτ
      exact fun bad => hσ (show f x = g (onIntegral σ x) by rw [← same]; exact bad)
    · exact ⟨1, Subgroup.one_mem _, mul_one σ⟩
  obtain ⟨σ, hσ, he⟩ := hH.isCompact.inter_iInter_nonempty U closed (by
    intro s
    obtain ⟨h,hh,hf⟩ := finite_orbit_agreement H f g eq s
    exact ⟨h,hh,Set.mem_iInter₂.mpr hf⟩)
  exact ⟨σ,hσ,Set.mem_iInter.mp he⟩

variable [Algebra R Ω]

/-- An automorphism preserving the chosen reduction on the integral
elements of an intermediate field can be corrected, without changing
its restriction there, to an automorphism in absolute inertia.
The intermediate field need not be normal or finite. -/
theorem lift_inertial (M : IntermediateField F E)
    (ψ : integralClosure R E →ₐ[R] Ω) (τ : E ≃ₐ[F] E)
    (fix : ∀ x : integralClosure R E, (x : E) ∈ M → ψ (onIntegral τ x) = ψ x) :
    ∃ σ : E ≃ₐ[F] E, Inertial ψ σ ∧ ∀ x ∈ M, σ x = τ x := by
  obtain ⟨h,hh,he⟩ := absolute_orbit M.fixingSubgroup
    (InfiniteGalois.fixingSubgroup_isClosed M) (ψ.comp (onIntegral τ)).toRingHom
    ψ.toRingHom (by
      intro x hx
      apply fix x
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hx)
  refine ⟨τ * h⁻¹, ?_, ?_⟩
  · intro u v huv
    have e := he (onIntegral h.symm u)
    change ψ (onIntegral τ (onIntegral h.symm u)) = ψ (onIntegral h (onIntegral h.symm u)) at e
    have left : v = onIntegral τ (onIntegral h.symm u) := Subtype.ext huv
    have right : onIntegral h (onIntegral h.symm u) = u :=
      Subtype.ext (h.apply_symm_apply u)
    rwa [← left, right] at e
  · intro x hx
    exact congrArg τ ((IntermediateField.mem_fixingSubgroup_iff M _).mp
      (M.fixingSubgroup.inv_mem hh) x hx)

/-- Restriction to a normal subextension preserves inertia in both
directions. The residue condition on the left is tested solely on the
integral elements of M, by viewing their reductions in the chosen Ω. -/
theorem restrict_inertial_iff (M : IntermediateField F E) [_root_.Normal F M]
    (ψ : integralClosure R E →ₐ[R] Ω) (u : M ≃ₐ[F] M) :
    (∀ (x y : integralClosure R E) (hx : (x : E) ∈ M),
      (y : E) = (u ⟨x,hx⟩ : E) → ψ y = ψ x) ↔
    ∃ σ : E ≃ₐ[F] E, Inertial ψ σ ∧ AlgEquiv.restrictNormalHom M σ = u := by
  constructor
  · intro hu
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective E u
    obtain ⟨σ,hσ,he⟩ := lift_inertial M ψ τ (by
      intro x hx
      exact hu x (onIntegral τ x) hx (AlgEquiv.restrictNormalHom_apply M τ ⟨x,hx⟩).symm)
    refine ⟨σ,hσ,AlgEquiv.ext fun x => Subtype.ext ?_⟩
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    exact he x x.property
  · rintro ⟨σ,hσ,rfl⟩ x y hx hy
    exact hσ x y (hy.trans (AlgEquiv.restrictNormalHom_apply M σ ⟨x,hx⟩))

/-- A single element is fixed by inertia precisely when every ambient
automorphism moving it is detected by a residue difference inside its
own simple extension. No Galois closure of that extension is required. -/
theorem fixed_iff_separation (ψ : integralClosure R E →ₐ[R] Ω) (z : E) :
    (∀ σ : E ≃ₐ[F] E, Inertial ψ σ → σ z = z) ↔
    ∀ τ : E ≃ₐ[F] E, τ z ≠ z →
      ∃ x : integralClosure R E, (x : E) ∈ IntermediateField.adjoin F ({z} : Set E) ∧
        ψ (onIntegral τ x) ≠ ψ x := by
  constructor
  · intro fixed τ moved
    by_contra! no
    obtain ⟨σ,hσ,agree⟩ := lift_inertial (IntermediateField.adjoin F ({z} : Set E)) ψ τ no
    exact moved ((agree z (IntermediateField.subset_adjoin F _ rfl)).symm.trans (fixed σ hσ))
  · intro detect σ hσ
    by_contra ne
    obtain ⟨x,_,hx⟩ := detect σ ne
    exact hx (hσ x (onIntegral σ x) rfl)

end ThreePlane.Place
