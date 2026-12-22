module

public import Schubert.PenZariskiPolynomial
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Polynomial tests on the rational points of an affine scheme -/

noncomputable section
namespace Schubert.PenScheme
open LinearMap Module MvPolynomial PenZariski

variable {K R V W : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Each linear coordinate of the vector family is given by a regular function. -/
def Regular (F : (R →ₐ[K] K) → V) : Prop :=
  ∀ l : V →ₗ[K] K, ∃ r : R, ∀ φ, l (F φ) = φ r

theorem Regular.map {F : (R →ₐ[K] K) → V} (hf : Regular F) (L : V →ₗ[K] W) :
    Regular (fun φ => L (F φ)) := fun l => hf (l.comp L)

theorem Regular.pair {F : (R →ₐ[K] K) → V} {G : (R →ₐ[K] K) → W}
    (hf : Regular F) (hg : Regular G) : Regular (fun φ => (F φ,G φ)) := by
  intro l
  obtain ⟨r,hr⟩ := hf (l.comp (inl K V W))
  obtain ⟨s,hs⟩ := hg (l.comp (inr K V W))
  refine ⟨r+s,fun φ => ?_⟩
  rw [map_add,← hr,← hs,comp_apply,comp_apply,← map_add]
  simp

theorem regular_pi {J : Type} [Fintype J] {D : J → Type} [∀ j, AddCommGroup (D j)]
    [∀ j, Module K (D j)] {F : (R →ₐ[K] K) → ∀ j, D j}
    (h : ∀ j, Regular (fun φ => F φ j)) : Regular F := by
  classical
  intro l
  choose r hr using fun j => h j (l.comp (single K D j))
  refine ⟨∑ j, r j,fun φ => ?_⟩
  rw [map_sum]
  simp only [← hr,comp_apply,← map_sum]
  congr 1
  ext j
  simp

theorem regular_scalar (r : R) : Regular (fun φ : R →ₐ[K] K => φ r) := by
  intro l
  refine ⟨r * algebraMap K R (l 1),fun φ => ?_⟩
  rw [map_mul,φ.commutes,Algebra.algebraMap_self_apply,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem Regular.polynomial {F : (R →ₐ[K] K) → V} (hf : Regular F)
    {J : Type} (L : V →ₗ[K] (J → K)) (p : MvPolynomial J K) :
    ∃ r : R, ∀ φ, aeval (L (F φ)) p = φ r := by
  choose q hq using fun j => hf ((proj j).comp L)
  refine ⟨aeval q p,fun φ => ?_⟩
  rw [comp_aeval_apply]
  congr 2
  exact funext fun j => hq j φ

theorem Regular.rank [FiniteDimensional K W] [FiniteDimensional K V]
    {F : (R →ₐ[K] K) → (W →ₗ[K] V)} (hf : Regular F)
    (φ : R →ₐ[K] K) (inj : Function.Injective (F φ)) :
    ∃ r : R, φ r ≠ 0 ∧ ∀ ψ : R →ₐ[K] K, ψ r ≠ 0 → Function.Injective (F ψ) := by
  let e := (finBasis K (W →ₗ[K] V)).equivFun
  obtain ⟨p,hp,full⟩ := rank_open e.symm.toLinearMap (e (F φ)) (by
    rw [LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]; exact inj)
  obtain ⟨r,hr⟩ := hf.polynomial e.toLinearMap p
  refine ⟨r,by rwa [← hr],fun ψ hψ => ?_⟩
  have h := full (e (F ψ)) (by rw [← hr] at hψ; exact hψ)
  rwa [LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at h

end Schubert.PenScheme
