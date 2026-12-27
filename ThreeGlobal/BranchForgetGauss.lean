module

public import ThreeGlobal.BranchForgetPartial

/-!
# Extending a valuation model by independent indeterminates

A nonzero polynomial over a valuation ring can be normalized by one
of its coefficients so that a unit coefficient remains. Localizing
at the generic residue point therefore again gives total divisibility.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open MvPolynomial ThreePlane.Pair

variable {A B L Ω I : Type} [CommRing A] [CommRing B] [Field L] [Field Ω]

private theorem common_divisor {J : Type} (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (c : J → A) (s : Finset J) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ k ∈ s, c i ∣ c k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,di⟩ := ih hn
      rcases total (c a) (c i) with h | h
      · refine ⟨a,Finset.mem_insert_self _ _,fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | e
        · exact dvd_refl _
        exact h.trans (di k e)
      refine ⟨i,Finset.mem_insert_of_mem hi,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | e
      · exact h
      exact di k e
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem primitive_factor [IsDomain A] (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (w : MvPolynomial I A →+* Ω)
    (hw : ∀ (q : MvPolynomial I A) i, q.coeff i = 1 → w q ≠ 0)
    (p : MvPolynomial I A) :
    ∃ (a : A) (q : MvPolynomial I A), p = C a * q ∧ w q ≠ 0 := by
  by_cases hp : p = 0
  · exact ⟨0,1,by rw [hp,map_zero,zero_mul],by rw [map_one]; exact one_ne_zero⟩
  obtain ⟨i,hi,di⟩ := common_divisor total p.coeff p.support (support_nonempty.mpr hp)
  have d : C (p.coeff i) ∣ p := (C_dvd_iff_dvd_coeff _ _).mpr fun k => by
    by_cases e : p.coeff k = 0
    · rw [e]; exact dvd_zero _
    exact di k (mem_support_iff.mpr e)
  obtain ⟨q,hq⟩ := d
  refine ⟨p.coeff i,q,hq,hw _ i ?_⟩
  have e := congrArg (fun r : MvPolynomial I A => r.coeff i) hq
  rw [coeff_C_mul] at e
  exact mul_left_cancel₀ (mem_support_iff.mp hi) (e.symm.trans (mul_one _).symm)

theorem gauss_total [IsDomain A] (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (w : MvPolynomial I A →+* Ω)
    (hw : ∀ (q : MvPolynomial I A) i, q.coeff i = 1 → w q ≠ 0) :
    ∀ a b : AtValue w, a ∣ b ∨ b ∣ a := by
  let V := AtValue w
  let l := algebraMap (MvPolynomial I A) V
  have : (RingHom.ker w).IsPrime := RingHom.ker_isPrime _
  have factor (z : V) : ∃ a : A, Associated z (l (C a)) := by
    obtain ⟨⟨p,s⟩,e⟩ := IsLocalization.surj (RingHom.ker w).primeCompl z
    obtain ⟨a,q,hq,hn⟩ := primitive_factor total w hw p
    have hu : IsUnit (l q) := (isUnit_map_iff (localValue w) _).mp
      (isUnit_iff_ne_zero.mpr ((DFunLike.congr_fun (localValue_comp w) q).trans_ne hn))
    have ht : IsUnit (l s.val) := IsLocalization.map_units V s
    have ev : z * l s.val = l (C a) * l q := by
      rw [← map_mul, ← hq]
      exact e
    obtain ⟨u,eu⟩ := hu
    obtain ⟨v,ev'⟩ := ht
    rw [← eu,← ev'] at ev
    exact ⟨a,associated_mul_unit_left_iff.mp
      (associated_mul_unit_right_iff.mp (show Associated (z * ↑v) (l (C a) * ↑u) from ev ▸ Associated.refl _))⟩
  intro x y
  obtain ⟨a,ha⟩ := factor x
  obtain ⟨b,hb⟩ := factor y
  rcases total a b with h | h
  · exact .inl ((ha.dvd_iff_dvd_left.trans hb.dvd_iff_dvd_right).mpr (map_dvd l (map_dvd C h)))
  exact .inr ((hb.dvd_iff_dvd_left.trans ha.dvd_iff_dvd_right).mpr (map_dvd l (map_dvd C h)))

variable {K : Type} [Field K] [Algebra K L] [Algebra K Ω] [Algebra K B]

theorem gauss_localize (j : B →ₐ[K] L) (hj : Function.Injective j)
    (w : B →ₐ[K] Ω) (σ : L ≃ₐ[K] L)
    (lift : ∀ p, ∃ q, j q = σ (j p) ∧ w q = w p) :
    ∃ v : AtValue w.toRingHom →ₐ[K] L, Function.Injective v ∧
      (∀ p, v (algebraMap B _ p) = j p) ∧
      ∀ z, ∃ y, v y = σ (v z) ∧ localAugment w y = localAugment w z := by
  let R := AtValue w.toRingHom
  let P := RingHom.ker w.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let l := algebraMap B R
  have hu (t : P.primeCompl) : IsUnit (j t.val) := isUnit_iff_ne_zero.mpr (by
    intro h
    exact t.property (show w t.val = 0 by rw [hj (h.trans (map_zero j).symm),map_zero]))
  let v : R →ₐ[K] L := IsLocalization.liftAlgHom hu
  let ρ := localAugment w
  have hv (p : B) : v (l p) = j p := IsLocalization.lift_eq hu p
  have hw (p : B) : ρ (l p) = w p := DFunLike.congr_fun (localValue_comp _) p
  refine ⟨v,?_,hv,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨⟨p,s⟩,e⟩ := IsLocalization.surj P.primeCompl z
    have h : v (z * l s.val) = v (l p) := congrArg v e
    rw [map_mul,hz,zero_mul,hv] at h
    have hp := hj (h.symm.trans (map_zero j).symm)
    apply (IsLocalization.map_units R s).mul_right_cancel
    rw [e,hp,map_zero,zero_mul]
  intro z
  obtain ⟨⟨p,s⟩,e⟩ := IsLocalization.surj P.primeCompl z
  obtain ⟨a,ha,ea⟩ := lift p
  obtain ⟨b,hb,eb⟩ := lift s.val
  have ub : IsUnit (l b) := (isUnit_map_iff ρ _).mp (isUnit_iff_ne_zero.mpr
    (fun hn => s.property (show w s.val = 0 from eb.symm.trans ((hw _).symm.trans hn))))
  obtain ⟨y,ey⟩ := (show l b ∣ l a from ub.dvd)
  refine ⟨y,?_,?_⟩
  · apply (ub.map v).mul_left_cancel
    rw [← map_mul,← ey,hv,hv,ha,hb,← map_mul,show j s.val * v z = j p from ?_]
    rw [← hv,mul_comm,← map_mul]
    exact (congrArg v e).trans (hv _)
  apply (ub.map ρ).mul_left_cancel
  change ρ (l b) * ρ y = ρ (l b) * ρ z
  rw [← map_mul,← ey,hw,hw,ea,eb,← hw s.val,mul_comm,← map_mul]
  exact ((congrArg ρ e).trans (hw _)).symm

end Branch

end ThreePlane.Exchange
