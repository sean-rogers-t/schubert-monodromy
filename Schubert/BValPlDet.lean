module

public import Schubert.RankOneDet
public import Schubert.BDetAnalytic
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-!
# A transverse kernel direction gives a simple determinant zero

For an analytic family of endomorphisms, divide the column indexed
by a fixed kernel vector by the local parameter. The analytic extension
of that column is the divided difference. The resulting map at zero
is invertible exactly when the first derivative crosses the image, under
the given one-dimensional kernel condition.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology Module

/-- Exact nonnegative order, retaining a local analytic unit. -/
def UnitOrder (f : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), f t = t ^ m * u t

theorem order_zero {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (ne : f 0 ≠ 0) : UnitOrder f 0 :=
  ⟨f,h,ne,Eventually.of_forall fun t => by rw [pow_zero,one_mul]⟩

theorem order_one {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (zero : f 0 = 0) (ne : deriv f 0 ≠ 0) :
    UnitOrder f 1 := by
  refine ⟨dslope f 0,h.dslope _,by rwa [dslope_same],Eventually.of_forall fun t => ?_⟩
  simpa only [sub_zero,zero,pow_one,smul_eq_mul] using (sub_smul_dslope f 0 t).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem det_nonzero {A : E →ₗ[ℂ] E} (inj : Function.Injective A) :
    LinearMap.det A ≠ 0 :=
  ((LinearMap.isUnit_iff_ker_eq_bot A).mpr (LinearMap.ker_eq_bot.mpr inj)).map LinearMap.det
    |>.ne_zero

theorem det_order_zero (A : ℂ → E →ₗ[ℂ] E) (an : ∀ x, AnalyticAt ℂ (fun t => A t x) 0)
    (inj : Function.Injective (A 0)) :
    UnitOrder (fun t => LinearMap.det (A t)) 0 :=
  order_zero (BDet.det_analyticAt A an) (det_nonzero inj)

private theorem det_scale (x : E) (l : E →ₗ[ℂ] ℂ) (hl : l x = 1) (t : ℂ) :
    LinearMap.det (LinearMap.id + l.smulRight ((t - 1) • x)) = t := by
  let b := finBasis ℂ E
  have cr : Global.cramerVec b LinearMap.id ((t - 1) • x) = (t - 1) • x := by
    simpa using Global.cramerVec_apply b LinearMap.id ((t - 1) • x)
  rw [Global.det_add_rankOne b,cr,LinearMap.det_id,map_smul,hl,smul_eq_mul,mul_one,add_sub_cancel]

/-- The derivative of the kernel column is nonzero modulo the central
image. This suffices for exact order one, with no determinant formula
for the derivative. -/
theorem det_order_one (A : ℂ → E →ₗ[ℂ] E) (an : ∀ x, AnalyticAt ℂ (fun t => A t x) 0)
    (x : E) (nx : x ≠ 0) (hx : A 0 x = 0)
    (span : ∀ y, A 0 y = 0 → ∃ c : ℂ, c • x = y)
    (cross : deriv (fun t => A t x) 0 ∉ LinearMap.range (A 0)) :
    UnitOrder (fun t => LinearMap.det (A t)) 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ nx
  let v := dslope (fun s => A s x) 0
  have av : AnalyticAt ℂ v 0 := (an x).dslope _
  have vx (t : ℂ) : t • v t = A t x := by
    simpa only [sub_zero,hx] using sub_smul_dslope (fun s => A s x) 0 t
  have outside : v 0 ∉ LinearMap.range (A 0) := by simpa only [v,dslope_same] using cross
  let B (t : ℂ) := A t + l.smulRight (v t - A t x)
  have ab (y) : AnalyticAt ℂ (fun t => B t y) 0 :=
    (an y).fun_add ((analyticAt_const (v:=l y)).fun_smul (av.fun_sub (an x)))
  have inj : Function.Injective (B 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    change A 0 y + l y • (v 0 - A 0 x) = 0 at hy
    rw [hx,sub_zero] at hy
    have ly : l y = 0 := by
      by_contra ne
      apply outside
      apply ((LinearMap.range (A 0)).smul_mem_iff ne).mp
      exact ⟨-y,by rw [map_neg,neg_eq_iff_add_eq_zero]; exact hy⟩
    rw [ly,zero_smul,add_zero] at hy
    obtain ⟨c,rfl⟩ := span y hy
    rw [map_smul,hl,smul_eq_mul,mul_one] at ly
    rw [ly,zero_smul]
  have bx (t) : B t x = v t := by
    change A t x + l x • (v t - A t x) = v t
    rw [hl,one_smul,add_sub_cancel]
  refine ⟨_,BDet.det_analyticAt B ab,det_nonzero inj,Eventually.of_forall fun t => ?_⟩
  let S : E →ₗ[ℂ] E := LinearMap.id + l.smulRight ((t - 1) • x)
  have fact : A t = (B t).comp S := by
    apply LinearMap.ext
    intro y
    change A t y = B t (y + l y • ((t - 1) • x))
    rw [map_add,map_smul,map_smul,bx,sub_smul,one_smul,vx]
    change A t y = A t y + l y • (v t - A t x) + l y • (A t x - v t)
    rw [add_assoc,← smul_add,sub_add_sub_cancel,sub_self,smul_zero,add_zero]
  change LinearMap.det (A t) = t ^ 1 * LinearMap.det (B t)
  rw [fact,LinearMap.det_comp,show S = _ from rfl,det_scale x l hl,pow_one,mul_comm]

end Schubert.BVal

