module

public import ThreeGlobal.ExchangeLRCoordinates
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Every plane admits a bounded normalized representative. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}
variable {M N : Mat n} {p r : Anchor n ι} {u v : Point n ι} {x : Data n q d}

variable {H : Submodule ℂ (V n)}

def Live (x : Data n q d) (u : Point n ι) : Prop :=
  ∀ i, ∃ j, col u.1 (x (.inr ⟨i,j⟩)) ≠ 0

private theorem matrix_of_lin (f : V n →ₗ[ℂ] U) : ∃ M : Mat n, lin M = f := by
  refine ⟨fun j => f (Pi.single j 1),?_⟩
  apply LinearMap.ext
  intro z
  have eq : (∑ j, z j • Pi.single j (1:ℂ)) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← eq,map_sum]
  ext i
  simp [lin_apply,col,Finset.sum_apply,mul_comm]

private theorem matrix_of_codim (h : finrank ℂ H + 2 = n) :
    ∃ M, ker M = H ∧ Function.Surjective (lin M) := by
  have eq : finrank ℂ (V n ⧸ H) = finrank ℂ U := by
    have e := H.finrank_quotient_add_finrank
    rw [finrank_pi,Fintype.card_fin] at e ⊢
    omega
  let e : (V n ⧸ H) ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ eq
  obtain ⟨M,he⟩ := matrix_of_lin (e.toLinearMap.comp H.mkQ)
  refine ⟨M,?_,?_⟩
  · unfold ker
    rw [he]
    ext z
    change (e (H.mkQ z) = 0) ↔ z ∈ H
    rw [map_eq_zero_iff e e.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rw [he]
  exact e.surjective.comp H.mkQ_surjective

theorem has_minor (onto : Function.Surjective (lin M)) :
    ∃ a, minor a M ≠ 0 := by
  by_contra! h
  have z (j : Fin n) : M j = 0 := by
    apply det_test
    intro y
    obtain ⟨v,rfl⟩ := onto y
    have he : v = ∑ k, v k • Pi.single k (1:ℂ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    change test M (M j) v = 0
    rw [he,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_smul]
    change v k • det (M j) (lin M (Pi.single k 1)) = _
    rw [lin_basis,show det (M j) (M k) = 0 from h ![j,k],smul_zero]
  obtain ⟨v,hv⟩ := onto (pin 0)
  have f := congrFun hv 0
  simp [lin_apply,col,z,pin] at f

private theorem bounded_matrix (onto : Function.Surjective (lin M)) :
    ∃ (a : Fin 2 → Fin n) (N : Mat n), ker N = ker M ∧
      (∀ i, N (a i) = pin i) ∧ ∀ j i, ‖N j i‖ ≤ 1 := by
  obtain ⟨b,hb⟩ := has_minor onto
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun t => ‖minor t M‖)
    (Finset.univ_nonempty_iff.mpr ⟨b⟩)
  have pos := lt_of_lt_of_le (norm_pos_iff.mpr hb) (ha b (Finset.mem_univ _))
  have h := norm_pos_iff.mp pos
  refine ⟨a,_,change_ker h,change_on h,fun j i => ?_⟩
  fin_cases i
  · change ‖det (M j) (M (a 1)) / minor a M‖ ≤ 1
    rw [norm_div,div_le_one pos]
    exact ha ![j,a 1] (Finset.mem_univ _)
  change ‖det (M (a 0)) (M j) / minor a M‖ ≤ 1
  rw [norm_div,div_le_one pos]
  exact ha ![a 0,j] (Finset.mem_univ _)

private theorem bounded_mark (h : ker M ∈ Planes x) (i : ι) :
    ∃ (k : Fin 2) (y : U), y k = 1 ∧ (∀ j, det y (col M (x (.inr ⟨i,j⟩))) = 0) ∧
      ∀ j, ‖y j‖ ≤ 1 := by
  by_cases some : ∃ j, col M (x (.inr ⟨i,j⟩)) ≠ 0
  · obtain ⟨j,hj⟩ := some
    let w := col M (x (.inr ⟨i,j⟩))
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖)
      Finset.univ_nonempty
    have pos : 0 < ‖w k‖ := by
      rcases U_ne hj with f|f
      · exact (norm_pos_iff.mpr f).trans_le (hk 0 (Finset.mem_univ _))
      exact (norm_pos_iff.mpr f).trans_le (hk 1 (Finset.mem_univ _))
    refine ⟨k,(w k)⁻¹ • w,inv_mul_cancel₀ (norm_pos_iff.mp pos),?_,?_⟩
    · intro t
      rw [det_scale,pair_zero h,mul_zero]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,inv_mul_le_iff₀ pos,mul_one]
    exact hk _ (Finset.mem_univ _)
  push Not at some
  refine ⟨0,pin 0,by simp [pin],fun j => by rw [some j,det_zero],?_⟩
  intro j
  fin_cases j <;> simp [pin]

theorem represent_bounded [Fintype ι] (h : H ∈ Planes x) :
    ∃ p u, Normal p u ∧ Solved x u ∧ ker u.1 = H ∧ ‖u‖ ≤ 1 := by
  obtain ⟨M,e,onto⟩ := matrix_of_codim h.1
  obtain ⟨a,N,hN,unit,b⟩ := bounded_matrix onto
  have sol : ker N ∈ Planes x := (hN.trans e).symm ▸ h
  choose k y hy ht hb using bounded_mark sol
  refine ⟨(a,k),(N,y),⟨unit,hy⟩,⟨fun j => sol.2.1 j,ht⟩,hN.trans e,?_⟩
  rw [Prod.norm_def,max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (b j),
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hb j)⟩

theorem represent [Fintype ι] (h : H ∈ Planes x) :
    ∃ p u, Normal p u ∧ Solved x u ∧ ker u.1 = H := by
  obtain ⟨p,u,a,b,c,_⟩ := represent_bounded h
  exact ⟨p,u,a,b,c⟩


end ThreePlane.Compute.LR.Chart
