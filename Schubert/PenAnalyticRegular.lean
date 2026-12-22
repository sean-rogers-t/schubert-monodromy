module

public import Schubert.PenGraph

@[expose] public section

/-!
# Analytic graph sections through regular solutions

Choose a pivot separately for the specified solution. The analytic
inverse of the marked frame projection at this pivot lifts the affine
family. Its graph entries give analytic coordinates of the unmarked
solution plane, including at an ordinary point over a branch value.
-/

noncomputable section
namespace Schubert.OneInput
open Filter Topology FrameMap Intrinsic Global Analytic PenSolutions PenFlag Reindex
open scoped ContDiff

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

private theorem inverse_at (z : SFrame ℂ α β a) (reg : Function.Bijective (differential z)) :
    ∃ G : Tgt α β a → Src α β a, AnalyticAt ℂ G (values z) ∧ G (values z) = sEquiv (a:=a) z ∧
      ∀ᶠ y in 𝓝 (values z), Analytic.coord (G y) = y := by
  let S := sEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)
  let T := tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)
  let L := LinearEquiv.ofBijective _ reg
  let W : Src α β a ≃L[ℂ] Tgt α β a :=
    (S.symm.trans (L.trans T)).toContinuousLinearEquiv
  have eq : fderiv ℂ Analytic.coord (S z) = (W : Src α β a →L[ℂ] Tgt α β a) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := S.surjective v
    refine (analytic_diff z w).trans ?_
    change _ = T (differential z (S.symm (S w)))
    rw [S.symm_apply_apply]
  have hf : ContDiffAt ℂ ω Analytic.coord (S z) := PenLocal.analytic_coord.contDiffAt
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [eq] at hd
  have he : values z = Analytic.coord (S z) := by
    change values z = values (S.symm (S z))
    rw [S.symm_apply_apply]
  rw [he]
  refine ⟨hf.localInverse hd (by simp),(hf.to_localInverse hd (by simp)).analyticAt,?_,?_⟩
  · exact (hf.hasStrictFDerivAt hd (by simp)).eventually_left_inverse.self_of_nhds
  · exact (hf.hasStrictFDerivAt hd (by simp)).eventually_right_inverse

private theorem regular_lift (z : SFrame ℂ α β a) (reg : Function.Bijective (differential z))
    (b : ℂ) (V : TargetSpace α β a) :
    ∃ Z : ℂ → SFrame ℂ α β a, Z b = z ∧ AnalyticAt ℂ (fun t => sEquiv (a:=a) (Z t)) b ∧
      ∀ᶠ t in 𝓝 b, ContinuousAt Z t ∧ forget (Z t) = forget z + (t-b) • V := by
  obtain ⟨G,ag,start,right⟩ := inverse_at z reg
  let S : SFrame ℂ α β a ≃L[ℂ] Src α β a := (sEquiv (a:=a)).toContinuousLinearEquiv
  let T := tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)
  let Y (t : ℂ) := values z + (t-b) • T V
  have yb : Y b = values z := by simp [Y]
  have ay : AnalyticAt ℂ Y b :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  have az : AnalyticAt ℂ (G ∘ Y) b := ag.comp_of_eq ay yb
  let Z := S.symm ∘ G ∘ Y
  refine ⟨Z,?_,?_,?_⟩
  · change S.symm (G (Y b)) = _
    rw [yb,start]
    exact S.symm_apply_apply _
  · have eq : (fun t => sEquiv (a:=a) (Z t)) = G ∘ Y := funext fun t => S.apply_symm_apply _
    rwa [eq]
  · have ty : Tendsto Y (𝓝 b) (𝓝 (values z)) := yb ▸ ay.continuousAt
    filter_upwards [az.eventually_continuousAt,ty.eventually right] with t ht eq
    refine ⟨S.symm.continuous.continuousAt.comp ht,T.injective ?_⟩
    rw [map_add,map_smul]
    exact eq

/-- A local section through any regular solution in a graph chart. -/
theorem regular_section (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) (b : ℂ)
    (H : Solutions (Fintype.card α) (planes (affineFrame i x v b)))
    (lines : Lines (affineFrame i x v b)) (reg : Regular H.val (planes (affineFrame i x v b))) :
    ∃ (A : ℂ → SolutionsGr ℂ α β) (p : Equiv.Perm (α ⊕ β)) (X : ℂ → Matrix β α ℂ),
      A b = point H ∧
      (∀ t, (A t).toSubmodule.map (Reindex.rows ℂ p).toLinearMap =
        LinearMap.range (ChartInputs.inc (X t).mulVecLin)) ∧
      (∀ r c, AnalyticAt ℂ (fun t => X t r c) b) ∧
      ∀ᶠ t in 𝓝 b, ContinuousAt A t ∧ IsSolution (affineFrame i x v t) (A t) := by
  obtain ⟨p,q,z,hz,hg,marks,bij⟩ := solution_pivot cap total (affineFrame i x v b)
    ((pencil_of_adapted i h).inj (some b)) H.val H.property.1 (lines H) reg
  obtain ⟨Z,zb,az,near⟩ := regular_lift z bij b (rearrange (velocity i v) p q)
  refine ⟨projectPlane p ∘ Z,p,fun t => (Z t).1.1,?_,fun t => unpivot_graph p (Z t),?_,?_⟩
  · rw [Function.comp_apply,zb]
    exact project_eq p hg
  · intro r c
    let l : Src α β a →L[ℂ] ℂ := ContinuousLinearMap.proj (.inr (.inl (r,c)))
    exact (l.analyticAt _).comp az
  · have live : ∀ᶠ t in 𝓝 b, ∀ j, (Z t).2.1 j ≠ 0 := by
      refine eventually_all.mpr fun j => ?_
      have ct : ContinuousAt (fun t => (Z t).2.1 j) b :=
        (continuous_apply j).continuousAt.comp near.self_of_nhds.1.snd.fst
      exact ct.eventually_ne (by rw [zb]; exact marks j)
    filter_upwards [live,near] with t alive ht
    have he : forget (Z t) = rearrange (affineFrame i x v t) p q := by
      rw [ht.2,hz,← affine_line,add_sub_cancel]
    exact ⟨(continuous_projectPlane p).continuousAt.comp ht.1,
      unpivot_meets p q _ _ he alive⟩

end Schubert.OneInput
