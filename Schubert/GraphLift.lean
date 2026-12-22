module

public import Schubert.GrassGraph
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! # Lifting graph charts from a residue field -/

namespace Schubert.GrassGraph
open Module

variable {R K V D C ι τ : Type*} [CommRing R] [Field K] [Algebra K R]
  [AddCommGroup V] [Module R V] [AddCommGroup D] [Module R D]
  [AddCommGroup C] [Module R C] [Fintype ι] [DecidableEq ι] [Fintype τ] {n : ℕ}

private theorem bijective_mod_identity (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (b : Basis ι R D) (f : D →ₗ[R] D)
    (hf : ∀ i j, ρ (b.repr (f (b i)) j) = if j = i then 1 else 0) :
    Function.Bijective f := by
  have unit : IsUnit (LinearMap.toMatrix b b f).det := by
    apply hρ
    rw [ρ.map_det]
    have mat : ρ.mapMatrix (LinearMap.toMatrix b b f) = 1 := by
      ext j i
      change ρ (LinearMap.toMatrix b b f j i) = (1 : Matrix ι ι K) j i
      rw [LinearMap.toMatrix_apply, Matrix.one_apply, hf]
    rw [mat, Matrix.det_one]
    exact one_ne_zero
  exact (LinearEquiv.ofIsUnitDet unit).bijective

/-- Lifts of a residue basis give a section after correcting their projection
by an automorphism of the domain. -/
private theorem lift_section (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (p : V →ₗ[R] D) (b : Basis ι R D) (N : Submodule R V)
    (lift : ∀ i : ι, ∃ x ∈ N, ∀ j : ι, ρ (b.repr (p x) j) = if j = i then 1 else 0) :
    ∃ t : D →ₗ[R] V, (∀ d, t d ∈ N) ∧ ∀ d, p (t d) = d := by
  choose x hx coeff using lift
  let g := b.constr R (fun i => (⟨x i,hx i⟩ : N))
  let f := p.comp (N.subtype.comp g)
  have bij : Function.Bijective f := by
    apply bijective_mod_identity ρ hρ b f
    intro i j
    simp only [f, g, LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply]
    exact coeff i j
  let u := LinearEquiv.ofBijective f bij
  exact ⟨N.subtype.comp (g.comp u.symm.toLinearMap), fun d => (g (u.symm d)).property,
    fun d => u.apply_symm_apply d⟩

/-- The Grassmannian quotient is projective, so the submodule admits
an ambient retraction. -/
private theorem ambient_retraction (N : Grassmannian R V n) :
    ∃ r : V →ₗ[R] V, (∀ x, r x ∈ N.toSubmodule) ∧ ∀ x ∈ N.toSubmodule, r x = x := by
  obtain ⟨s,hs⟩ := N.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.toSubmodule.mkQ_surjective)
  refine ⟨LinearMap.id - s.comp N.toSubmodule.mkQ, fun x => ?_, fun x hx => ?_⟩
  · change x - s (N.toSubmodule.mkQ x) ∈ N.toSubmodule
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change N.toSubmodule.mkQ (x - s (N.toSubmodule.mkQ x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs _).symm
  · have zero : N.toSubmodule.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, zero, map_zero, sub_zero]

/-- A Grassmannian point is in the graph chart if its projection lifts a
residue basis and its kernel vanishes under every reduced coordinate. -/
theorem projection_lift (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (e : V ≃ₗ[R] D × C) (b : Basis ι R D) (v : Basis τ R V) (N : Grassmannian R V n)
    (lift : ∀ i : ι, ∃ x ∈ N.toSubmodule,
      ∀ j : ι, ρ (b.repr (proj e x) j) = if j = i then 1 else 0)
    (ker : ∀ x ∈ N.toSubmodule, proj e x = 0 → ∀ φ : V →ₗ[R] R, ρ (φ x) = 0) :
    Function.Bijective ((proj e).comp N.toSubmodule.subtype) := by
  classical
  obtain ⟨t,mem,sec⟩ := lift_section ρ hρ (proj e) b N.toSubmodule lift
  refine ⟨?_, fun d => ⟨⟨t d,mem d⟩,sec d⟩⟩
  obtain ⟨r,range,fix⟩ := ambient_retraction N
  let T := r - t.comp ((proj e).comp r)
  have image (x : V) : T x ∈ N.toSubmodule := N.toSubmodule.sub_mem (range x) (mem _)
  have zero (x : V) : proj e (T x) = 0 := by
    change proj e (r x - t (proj e (r x))) = 0
    rw [map_sub, sec, sub_self]
  have bij : Function.Bijective ((LinearMap.id - T) : V →ₗ[R] V) := by
    apply bijective_mod_identity ρ hρ v
    intro i j
    have vanish : ρ (v.repr (T (v i)) j) = 0 := ker _ (image _) (zero _) (v.coord j)
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply, map_sub,
      vanish, sub_zero, Basis.repr_self_apply, apply_ite ρ, map_one, map_zero,
      show i = j ↔ j = i from eq_comm]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change proj e x.val = 0 at hx
  apply Subtype.ext
  change x.val = 0
  apply bij.injective
  rw [map_zero, LinearMap.sub_apply, LinearMap.id_apply]
  change x.val - (r x.val - t (proj e (r x.val))) = 0
  rw [fix _ x.property, hx, map_zero, sub_zero, sub_self]

end Schubert.GrassGraph
