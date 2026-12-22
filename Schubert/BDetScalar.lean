module

public import Schubert.BDetFrames
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # The scalar attached to a solution

The numerator and denominator have equal change-of-frame factors.
Only those factors are cancelled, so the equality also holds at zeros of
the determinant or any of the fixed comparison forms.
-/

noncomputable section
namespace Schubert.BDet
open Module LinearMap

variable {E F V ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V]

theorem same_range (G G' : E →ₗ[ℂ] V) (hG : Function.Injective G)
    (hG' : Function.Injective G') (h : range G = range G') :
    ∃ S : E ≃ₗ[ℂ] E, G' = G.comp S.toLinearMap := by
  let f := LinearEquiv.ofInjective G hG
  let g := LinearEquiv.ofInjective G' hG'
  let e := LinearEquiv.ofEq _ _ h.symm
  refine ⟨(g.trans e).trans f.symm, LinearMap.ext fun y => ?_⟩
  exact congrArg Subtype.val (f.apply_symm_apply (e (g y))).symm

theorem same_kernel (Q Q' : V →ₗ[ℂ] F) (hQ : Function.Surjective Q)
    (hQ' : Function.Surjective Q') (h : ker Q = ker Q') :
    ∃ L : F ≃ₗ[ℂ] F, Q' = L.toLinearMap.comp Q := by
  obtain ⟨A,hA⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr hQ)
  let f := Q'.comp A
  have eq (x) : f (Q x) = Q' x := by
    apply sub_eq_zero.mp
    change Q' (A (Q x)) - Q' x = 0
    rw [← map_sub, ← mem_ker, ← h, mem_ker, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hA (Q x))
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := hQ y
    rw [eq] at hy
    rw [← mem_ker, h, mem_ker]
    exact hy
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hQ' y
    exact ⟨Q x, eq x⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩, LinearMap.ext fun x => (eq x).symm⟩

private theorem rescale (H U : Submodule ℂ V) (x y : U) (hx : (x : V) ∈ H)
    (hy : (y : V) ∈ H) (line : finrank ℂ (H ⊓ U : Submodule ℂ V) = 1)
    (nx : x ≠ 0) (ny : y ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ y = r • x := by
  let u : (H ⊓ U : Submodule ℂ V) := ⟨x,hx,x.property⟩
  let v : (H ⊓ U : Submodule ℂ V) := ⟨y,hy,y.property⟩
  have nu : u ≠ 0 := fun h => by
    have hh := congrArg Subtype.val h
    exact nx (Subtype.ext hh)
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_ne_zero' u nu).mp line v
  have he : y = r • x := by
    have hh := congrArg Subtype.val hr.symm
    exact Subtype.ext hh
  exact ⟨r,fun e => ny (he.trans (by rw [e,zero_smul])),he⟩

variable [Fintype ι] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    (W : ι → Submodule ℂ V) (i : ι) (G : E →ₗ[ℂ] V) (Q : V →ₗ[ℂ] F)
    (v : ι → E) (m : ∀ j, W j) (l : ∀ j, W j →ₗ[ℂ] ℂ)
    (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ) (e : R ι F ≃ₗ[ℂ] D E F W)
    (ρ : V →ₗ[ℂ] E) (τ : F →ₗ[ℂ] V) (b : ι → ℕ)

/-- A total function with division in the field. For meromorphic statements
one uses its values away from the zeros of the denominator. -/
def scalar : ℂ :=
  BDet.det W i v m Q l ψ e * LinearMap.det (ρ.comp G) ^ finrank ℂ F *
    LinearMap.det (Q.comp τ) ^ finrank ℂ E /
    (LinearMap.det (Q.comp τ) ^ Fintype.card ι * (∏ j, l j (m j) ^ b j) * l i (m i) ^ 2)

theorem scalar_change (S : E ≃ₗ[ℂ] E) (L : F ≃ₗ[ℂ] F) (r : ι → ℂ)
    (hr : ∀ j, r j ≠ 0) (hd : ∀ j, finrank ℂ (W j) + b j = finrank ℂ F + 1) :
    scalar W i G Q v m l ψ e ρ τ b =
    scalar W i (G.comp S.toLinearMap) (L.toLinearMap.comp Q)
      (fun j => r j • S.symm (v j)) (fun j => r j • m j) l ψ e ρ τ b := by
  let d := BDet.det W i v m Q l ψ e
  let d' := BDet.det W i (fun j => r j • S.symm (v j)) (fun j => r j • m j)
    (L.toLinearMap.comp Q) l ψ e
  let a := LinearMap.det S.toLinearMap ^ finrank ℂ F
  let t := LinearMap.det L.toLinearMap ^ finrank ℂ E
  let z := ∏ j, r j ^ finrank ℂ (W j)
  let c := LinearMap.det L.toLinearMap ^ Fintype.card ι * (∏ j, r j ^ b j) * r i ^ 2
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j)
  have nc : c ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ L.isUnit_det'.ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j))) (pow_ne_zero 2 (hr i))
  have hp : (∏ j, r j ^ (finrank ℂ F + 1)) = z * (∏ j, r j ^ b j) := by
    rw [show z = _ from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_add, hd]
  have eq : d' * (a * t) = c * d := by
    apply mul_right_cancel₀ nz
    rw [mul_assoc d', show d' * (a * t * z) = _ from change_frames W i v m Q l ψ e S L r, hp]
    unfold c d
    ac_rfl
  unfold scalar
  rw [← comp_assoc S.toLinearMap, comp_assoc τ, LinearMap.det_comp, LinearMap.det_comp]
  simp only [map_smul, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  symm
  calc
    _ = c * (d * LinearMap.det (ρ.comp G) ^ finrank ℂ F *
        LinearMap.det (Q.comp τ) ^ finrank ℂ E) /
        (c * (LinearMap.det (Q.comp τ) ^ Fintype.card ι *
          (∏ j, l j (m j) ^ b j) * l i (m i) ^ 2)) := by
      congr 1
      · rw [← mul_assoc c, ← mul_assoc c, ← eq]
        unfold d' a t
        ac_rfl
      · unfold c
        ac_rfl
    _ = _ := mul_div_mul_left _ _ nc

/-- Any two solution frames, quotient coordinates, and nonzero representatives
of the same intersection lines give identical scalar values. -/
theorem scalar_eq (G' : E →ₗ[ℂ] V) (Q' : V →ₗ[ℂ] F) (v' : ι → E) (m' : ∀ j, W j)
    (H : Submodule ℂ V) (hd : ∀ j, finrank ℂ (W j) + b j = finrank ℂ F + 1)
    (lines : ∀ j, finrank ℂ (H ⊓ W j : Submodule ℂ V) = 1)
    (hG : Function.Injective G) (hR : range G = H)
    (hQ : Function.Surjective Q) (hK : ker Q = H)
    (hG' : Function.Injective G') (hR' : range G' = H)
    (hQ' : Function.Surjective Q') (hK' : ker Q' = H)
    (hv : ∀ j, G (v j) = m j) (hv' : ∀ j, G' (v' j) = m' j)
    (hm : ∀ j, m j ≠ 0) (hm' : ∀ j, m' j ≠ 0) :
    scalar W i G Q v m l ψ e ρ τ b = scalar W i G' Q' v' m' l ψ e ρ τ b := by
  obtain ⟨S,hS⟩ := same_range G G' hG hG' (hR.trans hR'.symm)
  obtain ⟨L,hL⟩ := same_kernel Q Q' hQ hQ' (hK.trans hK'.symm)
  choose r hr h using fun j => rescale H (W j) (m j) (m' j)
    (hR.le (show (m j : V) ∈ range G from ⟨v j,hv j⟩))
    (hR'.le (show (m' j : V) ∈ range G' from ⟨v' j,hv' j⟩))
    (lines j) (hm j) (hm' j)
  have he : v' = fun j => r j • S.symm (v j) := by
    funext j
    apply hG'
    rw [hv', h, hS, comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
      LinearEquiv.apply_symm_apply, map_smul, hv, Submodule.coe_smul_of_tower]
  rw [hS,hL,he,show m' = _ from funext h]
  exact scalar_change W i G Q v m l ψ e ρ τ b S L r hr hd

end Schubert.BDet
