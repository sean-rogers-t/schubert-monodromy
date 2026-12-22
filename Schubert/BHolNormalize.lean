module

public import Schubert.BHolLine

@[expose] public section

/-! # Power charts relative to a single fixed pencil coordinate -/

noncomputable section
namespace Schubert.BHol
open Filter Topology Module Intrinsic PenFlag OneInput BGen
open scoped Classical OnePoint

structure Change where
  g : ℂ → ℂ
  zero : g 0 = 0
  an : AnalyticAt ℂ g 0
  ne : deriv g 0 ≠ 0

theorem Change.near (u : Change) : Tendsto u.g (𝓝 0) (𝓝 0) := by
  simpa only [u.zero] using u.an.continuousAt.tendsto

/-- Uniformize an invertible fractional linear map after a power substitution. -/
private theorem solve (A B C D : ℂ) {n : ℕ} (hn : 0 < n)
    (det : B*C - A*D ≠ 0) (h : C ≠ 0) :
    ∃ u : Change, ∀ᶠ t in 𝓝 (0:ℂ),
      C + u.g t ^ n * D ≠ 0 ∧
      (A + u.g t ^ n * B) / (C + u.g t ^ n * D) = A/C + t^n := by
  let F (s : ℂ) := (B*C-A*D) - s^n * (D*C)
  have F0 : F 0 ≠ 0 := by simpa [F,zero_pow hn.ne'] using det
  have aF : AnalyticAt ℂ F 0 :=
    analyticAt_const.fun_sub ((analyticAt_id.pow n).fun_mul analyticAt_const)
  let R (s : ℂ) := C^2 / F s
  have ar : AnalyticAt ℂ R 0 := analyticAt_const.fun_div aF F0
  have nr : R 0 ≠ 0 := div_ne_zero (pow_ne_zero _ h) F0
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (R 0) hn
  have nx : x ≠ 0 := fun e => nr (hx.symm.trans (by rw [e,zero_pow hn.ne']))
  have ap : AnalyticAt ℂ (fun z : ℂ => z^n) x := analyticAt_id.pow n
  obtain ⟨q,hq,aq,_,eq,_⟩ := PenLocal.inverse_scalar ap (by
    rw [(hasDerivAt_pow n x).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ nx))
  rw [hx] at hq aq eq
  let g (t : ℂ) := t * q (R t)
  have ag : AnalyticAt ℂ g 0 := analyticAt_id.fun_mul (aq.comp ar)
  have g0 : g 0 = 0 := zero_mul _
  have dg : deriv g 0 ≠ 0 := by
    have d : HasDerivAt g (q (R 0)) 0 := by
      simpa [g] using! (hasDerivAt_id' (0 : ℂ)).mul (aq.comp ar).differentiableAt.hasDerivAt
    rwa [d.deriv,hq]
  refine ⟨⟨g,g0,ag,dg⟩,?_⟩
  have ac : AnalyticAt ℂ (fun t => C + g t^n * D) 0 :=
    analyticAt_const.fun_add ((ag.pow n).fun_mul analyticAt_const)
  have nc : C + g 0^n * D ≠ 0 := by simpa [g0,zero_pow hn.ne']
  filter_upwards [ar.continuousAt.tendsto.eventually eq,
    aF.continuousAt.eventually_ne F0,ac.continuousAt.eventually_ne nc] with s hr hf hc
  refine ⟨hc,?_⟩
  have rel : g s ^ n * F s = s^n * C^2 := by
    unfold g
    rw [mul_pow,hr,mul_assoc]
    exact congrArg _ (div_mul_cancel₀ _ hf)
  rw [div_eq_iff hc,add_mul,div_mul_eq_mul_div]
  apply mul_right_cancel₀ h
  rw [add_mul,add_mul,div_mul_cancel₀ _ h]
  unfold F at rel
  linear_combination rel

def Normal (u : ℂ → OnePoint ℂ) (b : OnePoint ℂ) (n : ℕ) : Prop :=
  (∀ c : ℂ, b = ↑c → ∀ᶠ s in 𝓝 (0:ℂ), u s = ↑(c+s^n)) ∧
  (b = ∞ → ∀ᶠ s in 𝓝[≠] (0:ℂ), u s = ↑((s^n)⁻¹))

theorem normalize (A B C D : ℂ) {n : ℕ} (hn : 0 < n) (det : B*C-A*D ≠ 0) :
    ∃ u : Change, Normal
      (fun s => frac (A+u.g s^n*B) (C+u.g s^n*D)) (frac A C) n := by
  by_cases h : C = 0
  · have ha : A ≠ 0 := by intro e; simp [e,h] at det
    obtain ⟨u,eq⟩ := solve C D A B hn (by
      rw [mul_comm D,mul_comm C,← neg_sub]; exact neg_ne_zero.mpr det) ha
    refine ⟨u,fun c hc => by simp [frac,h] at hc,fun _ => ?_⟩
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht nt
    have e := ht.2
    rw [h,zero_div,zero_add,zero_add] at e
    have nz : C + u.g t ^ n * D ≠ 0 := by
      intro bad
      have e' := ht.2
      rw [bad,zero_div,h,zero_div,zero_add] at e'
      exact pow_ne_zero n (show t ≠ 0 from nt) e'.symm
    rw [frac,ite_eq_right nz,← e,inv_div,h,zero_add]
  obtain ⟨u,eq⟩ := solve A B C D hn det h
  rw [show frac A C = (↑(A/C) : OnePoint ℂ) by rw [frac,ite_eq_right h]]
  refine ⟨u,fun c hc => ?_,fun hc => by simp at hc⟩
  filter_upwards [eq] with s hs
  rw [frac,ite_eq_right hs.1,hs.2,OnePoint.coe_injective hc]

end Schubert.BHol
