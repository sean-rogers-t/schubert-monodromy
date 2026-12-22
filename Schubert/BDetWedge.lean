module

public import Schubert.BDetWedgeForms
public import Schubert.BCutData
public import Schubert.PenGraph
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # The last row measures the order of the pencil derivative

Choose the alternating form once per flag. In any adapted affine parameter
the first two coordinates of a mark have ratio b + s^n. Differentiating
after clearing the denominator leaves n s^(n-1) times its square.
-/

noncomputable section
namespace Schubert.BDet
open Filter PenFlag PenMember OneInput BCut Intrinsic Global FrameInputs
open scoped Topology Classical

theorem wedge_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (p q : E →ₗ[ℂ] ℂ) (b c : ℂ) (hc : c ≠ 0)
    (n : ℕ) (hn : 0 < n) (w : ℂ → E) (hw : AnalyticAt ℂ w 0) (hq : q (w 0) ≠ 0)
    (eq : ∀ᶠ s in 𝓝 (0 : ℂ), p (w s) = (b + s ^ n) * q (w s)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      c * (q (w s) * p (deriv w s) - p (w s) * q (deriv w s)) = s ^ (n-1) * u s := by
  have aq : AnalyticAt ℂ (fun s => q (w s)) 0 :=
    (q.toContinuousLinearMap.analyticAt _).comp hw
  refine ⟨fun s => c * (n : ℂ) * q (w s) ^ 2, analyticAt_const.fun_mul (aq.pow 2),
    mul_ne_zero (mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne')) (pow_ne_zero _ hq), ?_⟩
  have he : (fun s => p (w s)) =ᶠ[𝓝 (0 : ℂ)] (fun s => (b + s ^ n) * q (w s)) := eq
  filter_upwards [hw.eventually_analyticAt, he.eventuallyEq_nhds] with s hs h
  have dp : HasDerivAt (fun t => p (w t)) (p (deriv w s)) s :=
    p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt
  have dq : HasDerivAt (fun t => q (w t)) (q (deriv w s)) s :=
    q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt
  have du := ((hasDerivAt_pow n s).const_add b).fun_mul dq
  have e : p (deriv w s) = (n : ℂ) * s ^ (n-1) * q (w s) + (b + s ^ n) * q (deriv w s) :=
    dp.unique (du.congr_of_eventuallyEq h)
  have hw' : p (w s) = (b + s ^ n) * q (w s) := h.eq_of_nhds
  rw [e, hw']
  ring

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

private theorem parameters (P : Flag ℂ α β a i) :
    ∃ u v : Ambient ℂ α β →ₗ[ℂ] ℂ, ∀ x ∈ P.hi, x ∈ P.lo ↔ u x = 0 ∧ v x = 0 := by
  obtain ⟨x,v,h,rfl⟩ := flagOf_surjective P
  obtain ⟨p,q,_,ker⟩ := leading_forms (extended x v i) h.1
  exact ⟨p,q,ker⟩

/-- The same form works in every affine chart, including a recentering at
the original infinity. There is no condition on the dimension of the tail. -/
theorem exists_wedge (P : Flag ℂ α β a i) :
    ∃ ψ : W P i →ₗ[ℂ] W P i →ₗ[ℂ] ℂ, (∀ w, ψ w w = 0) ∧
      ∀ g : ℂ → Base P, AffineParam g → ∀ n : ℕ, 0 < n →
      ∀ w : ℂ → W P i, AnalyticAt ℂ w 0 → (w 0 : Ambient ℂ α β) ∉ P.lo →
      (∀ᶠ s in 𝓝 (0 : ℂ), (w s : Ambient ℂ α β) ∈ underlying (g (s ^ n)).val i) →
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
        ∀ᶠ s in 𝓝 (0 : ℂ), ψ (w s) (deriv w s) = s ^ (n-1) * u s := by
  obtain ⟨u,v,ker⟩ := parameters P
  let j := (W P i).subtype
  refine ⟨wedge (u.comp j) (v.comp j), wedge_self _ _, ?_⟩
  intro g hg n hn w hw h0 hm
  obtain ⟨inst,x,y,h,b,flag,hg⟩ := hg
  let := inst
  let L := extended x y i
  have hi : LinearMap.range L = P.hi := congrArg Flag.hi flag
  have lo : LinearMap.range (tail L) = P.lo := congrArg Flag.lo flag
  have hk : ∀ z ∈ LinearMap.range L, z ∈ LinearMap.range (tail L) ↔ u z = 0 ∧ v z = 0 := by
    rw [hi,lo]
    exact ker
  obtain ⟨c,p,q,nc,hpq,hker,change⟩ := wedge_in_frame L h.1 u v hk
  have mem (z : W P i) : j z ∈ LinearMap.range L := by
    rw [hi]
    have hz : (z : Ambient ℂ α β) ∈ W P i := z.property
    have he : W P i = P.hi := by simp [BCut.W]
    exact he.le hz
  have eq : ∀ᶠ s in 𝓝 (0 : ℂ), p (j (w s)) = (b + s ^ n) * q (j (w s)) := by
    filter_upwards [hm] with s hs
    rw [hg] at hs
    change j (w s) ∈ LinearMap.range (frame (family i x y (some (b + s ^ n))) i) at hs
    obtain ⟨⟨r,z⟩,hz⟩ := hs
    rw [family_apply, coord] at hz
    rw [← hz, (hpq _ _ _).1, (hpq _ _ _).2, mul_comm]
  have hq : q (j (w 0)) ≠ 0 := by
    intro hq
    apply h0
    rw [← lo]
    apply (hker _ (mem (w 0))).mpr
    exact ⟨eq.self_of_nhds.trans (by rw [hq,mul_zero]),hq⟩
  obtain ⟨f,hf,nf,ef⟩ := wedge_order (p.comp j) (q.comp j) b c nc n hn w hw hq eq
  refine ⟨f,hf,nf,?_⟩
  filter_upwards [ef] with s hs
  exact (change _ (mem (w s)) _ (mem (deriv w s))).trans hs

end Schubert.BDet
