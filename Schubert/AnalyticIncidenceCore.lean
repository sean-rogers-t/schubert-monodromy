module

public import Schubert.AnalyticLocalFrames
public import Schubert.AnalyticPlaneBasic
public import Schubert.AnalyticExhaust

@[expose] public section

/-! # Local sections through arbitrary transverse solutions -/

noncomputable section
namespace Schubert.Analytic
open FrameMap FrameInputs Intrinsic Module Filter Topology Global

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def SolutionRanges (α β : Type) [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ) : Prop :=
  ∀ (dim : Fintype.card α + Fintype.card β = finrank ℂ (Ambient ℂ α β))
    (F : Locus α β a → (α → ℂ) →ₗ[ℂ] Ambient ℂ α β)
    (hf : ∀ t, Function.Injective (F t)) (t : Locus α β a),
    (∀ c, ContinuousAt (fun s => F s c) t) →
    ContinuousAt (fun s => planeRange dim (F s) (hf s)) t

/-- A section through an arbitrary solution, with no graph restriction
in either the input or the output Grassmannian. The value away from
the section's neighborhood is immaterial. -/
theorem transverse_section (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (columns : LocalInputColumns α β a) (ranges : SolutionRanges α β a)
    (x : Incidence α β a) :
    ∃ s : Locus α β a → Incidence α β a,
      s (project α β a x) = x ∧ ContinuousAt s (project α β a x) ∧
      ∀ᶠ C in 𝓝 (project α β a x), project α β a (s C) = C ∧ ContinuousAt s C := by
  classical
  let B := project α β a x
  let H := x.val.2.toSubmodule
  have dim : finrank ℂ H = Fintype.card α := solution_dim _
  obtain ⟨lines,reg⟩ := B.property ⟨H,dim,x.property⟩
  obtain ⟨y,inj,hy,cont⟩ := local_input_frames columns B
  have ln (i : ι) : finrank ℂ (H ⊓ planes (y B) i : Submodule ℂ _) = 1 := by
    rw [hy]; exact lines i
  obtain ⟨F,full,start,sol⟩ := solution_section cap total (inverse α β a) B y cont (inj B)
    H dim ln (by rw [hy]; exact reg)
  have size : Fintype.card α + Fintype.card β = finrank ℂ (Ambient ℂ α β) := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  let P (C : Locus α β a) := planeRange size (F C) (full C)
  have start' : P B = x.val.2 := Grassmannian.ext start
  let R (C : Locus α β a) := ∀ i, Meets (P C).toSubmodule (C.val i).toSubmodule
  have near : ∀ᶠ C in 𝓝 B, R C ∧ ContinuousAt P C := by
    filter_upwards [sol] with C hC
    refine ⟨?_,ranges size F full C hC.1⟩
    have m := hC.2
    rw [hy] at m
    exact m
  let s (C : Locus α β a) : Incidence α β a := if h : R C then ⟨(C,P C),h⟩ else x
  have eq (C : Locus α β a) (h : R C) : (s C).val = (C,P C) := by
    simp only [s,dite_eq_left h]
  have sec : ∀ᶠ C in 𝓝 B, project α β a (s C) = C ∧ ContinuousAt s C := by
    filter_upwards [near,near.eventually_nhds] with C hC hU
    refine ⟨congrArg Prod.fst (eq C hC.1),?_⟩
    apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    exact (continuousAt_id.prodMk hC.2).congr (hU.mono fun D hD => (eq D hD.1).symm)
  refine ⟨s,Subtype.ext ?_,sec.self_of_nhds.2,sec⟩
  exact (eq B near.self_of_nhds.1).trans (Prod.ext rfl start')

theorem transverse_cover_core [T2Space (Incidence α β a)] (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (columns : LocalInputColumns α β a) (ranges : SolutionRanges α β a)
    (d : ℕ) (count : ∀ B : Locus α β a,
      Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B.val)) = d) :
    IsCoveringMap (project α β a) := by
  refine cover_of_sections _ (continuous_subtypeVal.fst)
    (transverse_section cap total columns ranges) d ?_
  intro B
  obtain ⟨fin,card⟩ := count B
  exact ⟨Finite.of_injective (solutions B) (solutions B).injective,
    (Nat.card_congr (solutions B)).trans card⟩

end Schubert.Analytic
