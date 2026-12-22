module

public import Schubert.PenMember
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Coordinates on the complete geometric pencil

The affine and reciprocal charts use columns `x + t • v` and `v + s • x`.
On their overlap, setting `s = t⁻¹` changes the first column by a nonzero
scalar. The reciprocal frame therefore computes the limit at infinity.
-/

noncomputable section
namespace Schubert.PenParam
open PenFlag PenMember Global FrameMap Intrinsic Analytic FrameInputs Filter
open scoped Topology

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v)

private theorem continuous_of_moving {p : ℂ → Option ℂ}
    (hc : Continuous (fun s => member i x v h (p s) i)) :
    Continuous (fun s => member i x v h (p s)) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst j
    exact hc
  have he : (fun s => member i x v h (p s) j) = fun _ => member i x v h none j := by
    funext s
    apply Module.Grassmannian.ext
    exact (flagOf_fixed i x v h (p s) ⟨j,hj⟩).trans
      (flagOf_fixed i x v h none ⟨j,hj⟩).symm
  rw [he]
  exact continuous_const

theorem continuous_affine : Continuous (fun s : ℂ => member i x v h (some s)) := by
  refine continuous_of_moving i x v h (continuous_iff_continuousAt.mpr fun t => ?_)
  refine continuousAt_grass (fun s : ℂ => frame (family i x v (some s)) i)
    (fun s => (pencil_of_adapted i h).inj (some s) i) (fun _ => rfl) t ?_
  rintro ⟨c,w⟩
  simp only [family_apply, PenFlag.coord]
  exact ((extended x v i).continuous_of_finiteDimensional.comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousAt

private def reciprocal (s : ℂ) : Option ℂ :=
  if s = 0 then none else some s⁻¹

/-- The moving frame in the chart centered at infinity. -/
private def rescaled (s : ℂ) :
    (ℂ × (Fin (Fintype.card β - a i) → ℂ)) →ₗ[ℂ] Ambient ℂ α β :=
  (extended x v i).comp ({
    toFun := fun q => (q.1,q.1*s,q.2)
    map_add' := by intros; simp [add_mul]
    map_smul' := by intros; simp [mul_assoc] } :
    (ℂ × (Fin (Fintype.card β - a i) → ℂ)) →ₗ[ℂ] ℂ × ℂ × (Fin (Fintype.card β - a i) → ℂ))

private theorem range_rescaled (s : ℂ) :
    LinearMap.range (rescaled i x v s) = (member i x v h (reciprocal s) i).toSubmodule := by
  change LinearMap.range _ = LinearMap.range (frame (family i x v (reciprocal s)) i)
  apply le_antisymm
  · rintro _ ⟨⟨c,w⟩,rfl⟩
    by_cases hs : s = 0
    · subst s
      refine ⟨(c,w), ?_⟩
      rw [family_apply]
      change _ = extended x v i (c,c*0,w)
      simp [reciprocal, PenFlag.coord]
    · refine ⟨(c*s,w), ?_⟩
      rw [family_apply]
      change _ = extended x v i (c,c*s,w)
      simp [reciprocal, PenFlag.coord, hs]
  · rintro _ ⟨⟨c,w⟩,rfl⟩
    rw [family_apply]
    by_cases hs : s = 0
    · subst s
      refine ⟨(c,w), ?_⟩
      change extended x v i (c,c*0,w) = _
      simp [reciprocal, PenFlag.coord]
    · refine ⟨(c*s⁻¹,w), ?_⟩
      change extended x v i (c*s⁻¹,c*s⁻¹*s,w) = _
      simp [reciprocal, PenFlag.coord, hs]

private theorem continuous_reciprocal :
    Continuous (fun s : ℂ => member i x v h (reciprocal s)) := by
  refine continuous_of_moving i x v h (continuous_iff_continuousAt.mpr fun t => ?_)
  refine continuousAt_grass (rescaled i x v) ?_ (range_rescaled i x v h) t ?_
  · rintro s ⟨c,r⟩ ⟨d,w⟩ e
    have eq : (c,c*s,r) = (d,d*s,w) := h.1 e
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨eq.1,eq.2.2⟩
  · rintro ⟨c,w⟩
    change ContinuousAt (fun s : ℂ => extended x v i (c,c*s,w)) t
    exact ((extended x v i).continuous_of_finiteDimensional.comp
      (continuous_const.prodMk ((continuous_const.mul continuous_id).prodMk
        continuous_const))).continuousAt

theorem continuous_member :
    Continuous (fun t : OnePoint ℂ => member i x v h t) := by
  refine (OnePoint.continuous_iff _).mpr ⟨?_,continuous_affine i x v h⟩
  rw [Filter.coclosedCompact_eq_cocompact]
  have hinv : Tendsto (fun s : ℂ => s⁻¹) (cocompact ℂ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have hc := (continuous_reciprocal i x v h).continuousAt (x := 0) |>.tendsto
  rw [show reciprocal 0 = none by simp [reciprocal]] at hc
  refine (hc.comp hinv).congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
  have hne : t ≠ 0 := ht
  change member i x v h (reciprocal t⁻¹) = member i x v h (some t)
  simp [reciprocal,hne]

/-- The complete geometric pencil is parametrized by the compactified complex plane. -/
def homeomorph : OnePoint ℂ ≃ₜ {B // Belongs (flagOf i x v h) B} := by
  let f : OnePoint ℂ → {B // Belongs (flagOf i x v h) B} :=
    fun t => ⟨member i x v h t,member_belongs i x v h t⟩
  have hc : Continuous f := (continuous_member i x v h).subtype_mk _
  have hb : Function.Bijective f := by
    obtain ⟨hi,hs⟩ := member_bij i x v h
    refine ⟨fun t u e => hi (congrArg Subtype.val e), ?_⟩
    intro B
    obtain ⟨t,ht⟩ := (hs B.val).mp B.property
    exact ⟨t,Subtype.ext ht⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp] theorem homeomorph_apply (t : OnePoint ℂ) :
    (homeomorph i x v h t).val = member i x v h t := rfl

/-- The ordinary affine parameter gives an open embedding into the geometric pencil. -/
theorem affine_open :
    Topology.IsOpenEmbedding (fun t : ℂ => (⟨member i x v h (some t),
      member_belongs i x v h _⟩ : {B // Belongs (flagOf i x v h) B})) :=
  (homeomorph i x v h).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

end Schubert.PenParam
