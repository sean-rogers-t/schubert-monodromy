module

public import Schubert.BCellBasic

@[expose] public section

/-! # A square model of the one-point compactification of the complex plane

A coordinatewise homeomorphism identifies the complex plane with an open
square. Collapsing the complement to infinity gives a continuous map on
the entire real plane. Splitting the square along its horizontal diameter
makes the two closed hemispheres explicit.
-/

noncomputable section
namespace Schubert.BCell
open Set Metric Topology
open scoped OnePoint Classical

theorem mem_interval {t : ℝ} : t ∈ ball 0 1 ↔ t ∈ Ioo (-1) 1 := by
  simp [mem_ball, abs_lt]

theorem mem_closedInterval {t : ℝ} : t ∈ closedBall 0 1 ↔ t ∈ Icc (-1) 1 := by
  simp [mem_closedBall, abs_le]

theorem mem_square {x : ℝ × ℝ} :
    x ∈ ball 0 1 ↔ x.1 ∈ Ioo (-1) 1 ∧ x.2 ∈ Ioo (-1) 1 := by
  simp [mem_ball, Prod.norm_def, max_lt_iff, abs_lt]

theorem mem_closedSquare {x : ℝ × ℝ} :
    x ∈ closedBall 0 1 ↔ x.1 ∈ Icc (-1) 1 ∧ x.2 ∈ Icc (-1) 1 := by
  simp [mem_closedBall, Prod.norm_def, max_le_iff, abs_le]

namespace Square

/-- Compression along one real coordinate, preserving zero. -/
def squeeze : ℝ ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨x / (1 + |x|), abs_lt.mp (by
    have h : 0 < 1 + |x| := by positivity
    rw [abs_div, abs_of_pos h]
    exact (div_lt_one h).mpr (by linarith))⟩
  invFun x := x.val / (1 - |x.val|)
  left_inv x := by
    have h : 0 < 1 + |x| := by positivity
    change x / (1 + |x|) / (1 - |x / (1 + |x|)|) = x
    simp [field, abs_div, abs_of_pos h]
  right_inv x := by
    have h : 0 < 1 - |x.val| := sub_pos.mpr (abs_lt.mpr x.property)
    apply Subtype.ext
    change x.val / (1 - |x.val|) / (1 + |x.val / (1 - |x.val|)|) = x.val
    simp [field, abs_div, abs_of_pos h]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.div (continuous_const.add continuous_id.abs)
      (fun x => ne_of_gt (show 0 < 1 + |x| by positivity))
  continuous_invFun :=
    continuous_subtypeVal.div (continuous_const.sub continuous_subtypeVal.abs)
      (fun x => ne_of_gt (sub_pos.mpr (abs_lt.mpr x.property)))

@[simp] theorem squeeze_zero : (squeeze 0).val = 0 := by
  change 0 / (1 + |(0 : ℝ)|) = 0
  exact zero_div _

def compress (z : ℂ) : ℝ × ℝ := ((squeeze z.re).val, (squeeze z.im).val)

theorem compress_open : IsOpenEmbedding compress := by
  have h : IsOpenEmbedding (fun t => (squeeze t).val) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp squeeze.isOpenEmbedding
  exact (h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

theorem range_compress : range compress = ball 0 1 := by
  ext x
  rw [mem_square]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(squeeze z.re).property,(squeeze z.im).property⟩
  · rintro ⟨h,k⟩
    obtain ⟨a,ha⟩ := squeeze.surjective ⟨x.1,h⟩
    obtain ⟨b,hb⟩ := squeeze.surjective ⟨x.2,k⟩
    exact ⟨⟨a,b⟩,Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)⟩

def wrap (x : ℝ × ℝ) : OnePoint ℂ :=
  if x ∈ range compress then ↑(Function.invFun compress x) else ∞

@[simp] theorem wrap_compress (z : ℂ) : wrap (compress z) = z := by
  rw [wrap, ite_eq_left (mem_range_self z), Function.leftInverse_invFun compress_open.injective z]

theorem wrap_eq_infty {x : ℝ × ℝ} : wrap x = ∞ ↔ x ∉ ball 0 1 := by
  rw [← range_compress]
  by_cases h : x ∈ range compress
  · rw [wrap, ite_eq_left h]
    exact iff_of_false (OnePoint.coe_ne_infty _) (not_not.mpr h)
  simp [wrap,h]

theorem wrap_eq {x y : ℝ × ℝ} (h : wrap x = wrap y) :
    x = y ∨ (x ∉ ball 0 1 ∧ y ∉ ball 0 1) := by
  rw [← range_compress]
  by_cases hx : x ∈ range compress
  · obtain ⟨u,rfl⟩ := hx
    rw [wrap_compress] at h
    by_cases hy : y ∈ range compress
    · obtain ⟨v,rfl⟩ := hy
      rw [wrap_compress] at h
      exact .inl (congrArg compress (OnePoint.coe_injective h))
    rw [wrap,ite_eq_right hy] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  exact .inr ⟨hx, by rw [range_compress,← wrap_eq_infty,← h,wrap_eq_infty,← range_compress]
                     exact hx⟩

private theorem preimage_wrap {U : Set (OnePoint ℂ)} (h : ∞ ∉ U) :
    wrap ⁻¹' U = compress '' (OnePoint.some ⁻¹' U) := by
  ext x
  constructor
  · intro hx
    by_cases hx' : x ∈ range compress
    · obtain ⟨z,rfl⟩ := hx'
      exact ⟨z,by simpa only [mem_preimage,wrap_compress] using hx,rfl⟩
    exact (h (by simpa only [mem_preimage,wrap,ite_eq_right hx'] using hx)).elim
  · rintro ⟨z,hz,rfl⟩
    simpa only [mem_preimage,wrap_compress] using hz

theorem continuous_wrap : Continuous wrap := by
  rw [continuous_def]
  intro U hU
  obtain ⟨hc,ho⟩ := OnePoint.isOpen_def.mp hU
  by_cases h : ∞ ∈ U
  · rw [← isClosed_compl_iff,← preimage_compl,preimage_wrap (not_not.mpr h),preimage_compl]
    exact ((hc h).image compress_open.continuous).isClosed
  rw [preimage_wrap h]
  exact compress_open.isOpenMap _ ho

end Square
end Schubert.BCell
