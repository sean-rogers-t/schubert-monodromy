module

public import Schubert.PenTotal
public import Schubert.PenDisk
public import Schubert.PenParam

@[expose] public section

/-! # The local ramification index of the actual incidence map -/

noncomputable section
namespace Schubert.OneInput
open Topology Filter

variable {E B L : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace L]

/-- Open local coordinates in which the projection is the square map.
The source chart parametrizes an open subset of the actual total space. -/
def IndexTwo (π : E → B) (x : E) : Prop :=
  ∃ (g : ℂ → B) (U : Set ℂ) (hz : (0 : ℂ) ∈ U) (f : U → E),
    IsOpenEmbedding g ∧ IsOpen U ∧ IsOpenEmbedding f ∧ f ⟨0,hz⟩ = x ∧
      ∀ s : U, π (f s) = g (s.val ^ 2)

/-- An index-two chart really prevents local injectivity at the center. -/
theorem IndexTwo.ramified {π : E → B} {x : E} (h : IndexTwo π x) :
    ¬ IsLocalHomeomorphOn π {x} := by
  rintro loc
  obtain ⟨g,U,hz,f,_,op,hf,h0,pow⟩ := h
  obtain ⟨V,hV,hj⟩ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp loc x (Set.mem_singleton x)
  have nh : Subtype.val '' (f ⁻¹' V) ∈ 𝓝 (0:ℂ) :=
    op.isOpenMap_subtypeVal.image_mem_nhds (hf.continuous.continuousAt.preimage_mem_nhds
      (show V ∈ 𝓝 (f ⟨0,hz⟩) by rwa [h0]))
  have neg : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have nz : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z,ne,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ :=
    (nz.and ((show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ Subtype.val '' (f ⁻¹' V) ∧
      -z ∈ Subtype.val '' (f ⁻¹' V) from inter_mem nh (neg nh)).filter_mono nhdsWithin_le_nhds)).exists
  have eq : π (f u) = π (f v) := by rw [pow,pow,eu,ev,neg_sq]
  have e : (⟨f u,hu⟩ : V) = ⟨f v,hv⟩ := hj.injective eq
  have he := congrArg Subtype.val (hf.injective (congrArg Subtype.val e))
  rw [eu,ev] at he
  exact (mul_ne_zero two_ne_zero ne) (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)

/-- If both a local section and its projection are open embeddings,
the projection is a local homeomorphism over the section. -/
theorem ordinary_of_section (π : E → B) (s : L → E) (hs : IsOpenEmbedding s)
    (hp : IsOpenEmbedding (π ∘ s)) (x : L) : IsLocalHomeomorphOn π {s x} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  rintro _ rfl
  refine ⟨Set.range s,hs.isOpen_range.mem_nhds (Set.mem_range_self x),?_⟩
  let e := hs.toIsEmbedding.toHomeomorph
  have eq : (Set.range s).domRestrict π = (π ∘ s) ∘ e.symm := by
    funext y
    exact congrArg π (congrArg Subtype.val (e.apply_symm_apply y).symm)
  rw [eq]
  exact hp.comp e.symm.isOpenEmbedding

/-- Exactly one simple ramification over the specified base point. -/
def OneDouble (π : E → B) (b : B) : Prop :=
  ∃ x, π x = b ∧ IndexTwo π x ∧
    ∀ y, π y = b → y ≠ x → IsLocalHomeomorphOn π {y}

theorem OneDouble.unique {π : E → B} {b : B} (h : OneDouble π b) :
    ∃! x, π x = b ∧ ¬ IsLocalHomeomorphOn π {x} := by
  obtain ⟨x,e,ind,good⟩ := h
  exact ⟨x,⟨e,ind.ramified⟩,fun y h => Classical.byContradiction fun ne =>
    h.2 (good y h.1 ne)⟩

end Schubert.OneInput
