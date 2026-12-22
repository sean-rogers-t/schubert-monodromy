module

public import Schubert.FoldCondition

@[expose] public section

/-!
# A polynomial certificate for an obstructed kernel line

Let M be square and Q homogeneous quadratic. At a singular matrix, the
nonvanishing of adj(M) Q(adj(M) b) excludes *any* nonzero x satisfying
Mx = 0 and Q(x) in the range of M. Conversely a corank-one example
with this obstruction supplies b. These tests use no division by a minor.
-/

noncomputable section
namespace Schubert.Fold
open Matrix

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

theorem unchanged (M : Matrix σ σ K) (b v : σ → K) (j : σ) (hv : v j = 0) :
    M.updateCol j b *ᵥ v = M *ᵥ v := by
  funext r
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · simp [hi,hv]
  simp [updateCol_ne hi]

theorem cramer_nonzero (M : Matrix σ σ K) (x b : σ → K)
    (hx : x ≠ 0) (ker : ∀ v, M *ᵥ v = 0 → ∃ c : K, v = c • x)
    (outside : ¬ ∃ y, M *ᵥ y = b) : M.cramer b ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  suffices (M.updateCol j b).det ≠ 0 from fun h => this ((congrFun h j))
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  apply (injective_iff_map_eq_zero (M.updateCol j b).mulVecLin).mpr
  intro v hv
  change M.updateCol j b *ᵥ v = 0 at hv
  have hjv : v j = 0 := by
    by_contra hn
    let t : σ → K := Pi.single j (v j)
    have ht : M.updateCol j b *ᵥ t = (v j) • b := by
      funext r
      simp [t,mulVec,dotProduct,Pi.single_apply,mul_ite,mul_comm]
    apply outside
    refine ⟨(v j)⁻¹ • (t - v),?_⟩
    rw [mulVec_smul,← unchanged M b (t - v) j (by simp [t]),mulVec_sub,ht,hv,sub_zero,
      inv_smul_smul₀ hn]
  rw [unchanged M b v j hjv] at hv
  obtain ⟨c,rfl⟩ := ker v hv
  rw [Pi.smul_apply,smul_eq_mul] at hjv
  rw [(mul_eq_zero.mp hjv).resolve_right hj,zero_smul]

theorem cramer_kernel (M : Matrix σ σ K) (b : σ → K)
    (det : M.det = 0) (hb : M.cramer b ≠ 0)
    (v : σ → K) (hv : M *ᵥ v = 0) : ∃ c : K, v = c • M.cramer b := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  change M.cramer b j ≠ 0 at hj
  have inj : Function.Injective (M.updateCol j b).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hj))
  refine ⟨v j / M.cramer b j,sub_eq_zero.mp (inj ?_)⟩
  rw [unchanged M b _ j (by simp [hj]),mulVec_sub,mulVec_smul,
    mulVec_cramer,det,hv,zero_smul,smul_zero,sub_zero,mulVec_zero]

def certificate {R : Type*} [CommRing R] (M : Matrix σ σ R)
    (Q : (σ → R) → (σ → R)) (b : σ → R) := M.cramer (Q (M.cramer b))

variable (M : Matrix σ σ K) (Q : (σ → K) → (σ → K))
    (quad : ∀ (t : K) x, Q (t • x) = t ^ 2 • Q x)

include quad in
theorem cert_of_fold (x : σ → K) (hx : x ≠ 0) (zero : M *ᵥ x = 0)
    (ker : ∀ v, M *ᵥ v = 0 → ∃ c : K, v = c • x)
    (outside : ¬ ∃ y, M *ᵥ y = Q x) :
    M.det = 0 ∧ certificate M Q (Q x) ≠ 0 := by
  have det : M.det = 0 := by
    by_contra h
    exact hx ((mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr h))) (zero.trans (mulVec_zero M).symm))
  have hn := cramer_nonzero M x _ hx ker outside
  obtain ⟨c,hc⟩ := ker (M.cramer (Q x)) (by rw [mulVec_cramer,det,zero_smul])
  have nc : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hn hc
  refine ⟨det,?_⟩
  unfold certificate
  rw [hc,quad,map_smul]
  exact smul_ne_zero (pow_ne_zero _ nc) hn

include quad in
theorem obstruction (b : σ → K) (det : M.det = 0) (hc : certificate M Q b ≠ 0)
    (x y : σ → K) (ker : M *ᵥ x = 0) (second : M *ᵥ y = Q x) : x = 0 := by
  have hb : M.cramer b ≠ 0 := by
    intro h
    have z := quad 0 (0 : σ → K)
    simp at z
    exact hc (by simp [certificate,h,z])
  obtain ⟨c,rfl⟩ := cramer_kernel M b det hb x ker
  by_cases h : c = 0
  · rw [h,zero_smul]
  have hh : M.cramer (M *ᵥ y) = 0 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,det,zero_smul,zero_mulVec]
  rw [second,quad,map_smul] at hh
  exact (smul_ne_zero (pow_ne_zero _ h) hc hh).elim

end Schubert.Fold
