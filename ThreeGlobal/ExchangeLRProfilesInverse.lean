module

public import ThreeGlobal.ExchangeLRBranchInverse

/-! An elementary lifting lemma for an equation with a bilinear error. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Filter
open scoped Topology

theorem implicit_quad {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {G : E × E → E × E → E}
    (bil : IsBilinearMap ℂ G) :
    ∃ f : E → E, f 0 = 0 ∧ ContinuousAt f 0 ∧
      ∀ᶠ y in 𝓝 0, f y - y + G (y,f y) (y,f y) = 0 := by
  let F := fun z : E × E => z.2 - z.1 + G z z
  let H : E × E →ₗ[ℂ] E × E →L[ℂ] E :=
    { toFun := fun z => (bil.toLinearMap z).toContinuousLinearMap
      map_add' := fun a b => ContinuousLinearMap.ext (fun z => bil.add_left a b z)
      map_smul' := fun c a => ContinuousLinearMap.ext (fun z => bil.smul_left c a z) }
  have smooth : ContDiff ℂ 1 F := (contDiff_snd.sub contDiff_fst).add
    (H.toContinuousLinearMap.contDiff.clm_apply contDiff_id)
  have diff (v : E) : HasDerivAt (fun t : ℂ => F (0,0 + t • v)) v 0 := by
    have eq (t : ℂ) : F (0,0+t • v) = t • v + (t*t) • G (0,v) (0,v) := by
      unfold F
      rw [zero_add,sub_zero,show ((0,t • v) : E × E) = t • (0,v) by simp,
        bil.smul_left,bil.smul_right,smul_smul]
      rfl
    simp only [eq]
    have ht := hasDerivAt_id' (0 : ℂ)
    have h := (ht.smul_const v).add ((ht.mul ht).smul_const (G (0,v) (0,v)))
    simp only [one_smul,mul_zero,zero_mul,add_zero,zero_smul] at h
    exact h
  have base : F (0,0) = 0 := by
    have z := bil.smul_left 0 (0,0) (0,0)
    simp only [F,sub_zero,zero_add]
    rw [zero_smul,zero_smul] at z
    exact z
  obtain ⟨f,h,c,hf,_⟩ := Chart.inverse_branch rfl smooth diff (fun _ he => he) base
  exact ⟨f,h,c,hf⟩

end ThreePlane.Compute.LR.Profiles
