module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Schubert.PenLocal
open Filter
open scoped Topology ContDiff

/-!
# The power normal form of a ramified complex analytic germ

Factor out the first nonzero power in the expansion at zero. An analytic
root of the remaining unit exists by inverting the power map away from
zero. Multiplication by this root gives the desired change of parameter.
-/

/-- An analytic function with nonzero derivative has an analytic local inverse. -/
theorem inverse_scalar {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, g (f x) = x ∧ AnalyticAt ℂ g (f x) ∧ deriv g (f x) ≠ 0 ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  have H := hf.hasStrictDerivAt
  have hc : ContDiffAt ℂ ω f x := hf.contDiffAt
  have he := (H.hasStrictFDerivAt_equiv hd).hasFDerivAt
  refine ⟨H.localInverse _ _ _ hd, (H.eventually_left_inverse hd).self_of_nhds,
    (hc.to_localInverse he (by simp)).analyticAt, ?_,
    H.eventually_right_inverse hd, H.eventually_left_inverse hd⟩
  rw [(H.to_localInverse hd).hasDerivAt.deriv]
  exact inv_ne_zero hd

private theorem unit_root {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h0 : u 0 ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, b z ^ n = u z := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) hn
  have ha' : a ≠ 0 := by
    intro h
    exact h0 (ha.symm.trans (by rw [h, zero_pow hn.ne']))
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ n) a := analyticAt_id.pow n
  have hd : deriv (fun z : ℂ => z ^ n) a ≠ 0 := by
    rw [(hasDerivAt_pow n a).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha')
  obtain ⟨r, hr, har, _, H, _⟩ := inverse_scalar hp hd
  rw [ha] at hr har H
  refine ⟨r ∘ u, har.comp hu, ?_, hu.continuousAt.tendsto.eventually H⟩
  exact (show r (u 0) ≠ 0 by rw [hr]; exact ha')

private theorem mul_id_deriv {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) :
    HasDerivAt (fun z => z * b z) (b 0) 0 := by
  simpa using! (hasDerivAt_id' (0 : ℂ)).mul hb.differentiableAt.hasDerivAt

private theorem ramified_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hd : deriv f 0 = 0) (hne : ¬ ∀ᶠ z in 𝓝 0, f z = f 0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, f z - f 0 = z ^ n * u z := by
  have hf' : AnalyticAt ℂ (fun z => f z - f 0) 0 := hf.fun_sub analyticAt_const
  obtain ⟨n, u, hu, h0, he⟩ := hf'.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (by simpa only [sub_eq_zero] using hne)
  simp only [sub_zero, smul_eq_mul] at he
  refine ⟨n, ?_, u, hu, h0, he⟩
  match n with
  | 0 =>
    have hz := he.self_of_nhds
    simp only [sub_self, pow_zero, one_mul] at hz
    exact (h0 hz.symm).elim
  | 1 =>
    simp only [pow_one] at he
    have h := (mul_id_deriv hu).congr_of_eventuallyEq
      (show (fun z => f z - f 0) =ᶠ[𝓝 0] (fun z => z * u z) from he)
    exact (h0 ((h.unique (hf.differentiableAt.hasDerivAt.sub_const (f 0))).trans hd)).elim
  | _ + 2 => exact Nat.le_add_left _ _

/-- In a local analytic coordinate centered at zero, a nonconstant germ
with zero derivative is a power of order at least two, up to translation. -/
theorem normal_form {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hd : deriv f 0 = 0) (hne : ¬ ∀ᶠ z in 𝓝 0, f z = f 0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ g : ℂ → ℂ, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧ deriv g 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, f (g s) = f 0 + s ^ n := by
  obtain ⟨n, hn, u, hu, h0, he⟩ := ramified_factor hf hd hne
  obtain ⟨b, hb, hb0, hb'⟩ := unit_root hu h0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
  have ha : AnalyticAt ℂ (fun z => z * b z) 0 := analyticAt_id.fun_mul hb
  obtain ⟨g, hg, hag, hdg, hr, _⟩ := inverse_scalar ha
    (by rw [(mul_id_deriv hb).deriv]; exact hb0)
  rw [zero_mul] at hg hag hdg hr
  refine ⟨n, hn, g, hg, hag, hdg, ?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg] using hag.continuousAt.tendsto
  filter_upwards [hr, ht.eventually he, ht.eventually hb'] with s h₁ h₂ h₃
  rw [← sub_eq_iff_eq_add', h₂, ← h₃, ← mul_pow, h₁]

end Schubert.PenLocal

