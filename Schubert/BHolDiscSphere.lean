module

public import Schubert.BHolData

@[expose] public section

/-! # Reciprocal parameter at infinity and the degree on the base sphere -/

noncomputable section
namespace Schubert.BHol.Sphere
open Filter Topology Set
open scoped Classical OnePoint

def recip (t : ℂ) : OnePoint ℂ := if t = 0 then ∞ else ↑(t⁻¹)

@[simp] theorem recip_zero : recip 0 = ∞ := by simp [recip]

theorem recip_of_ne {t : ℂ} (h : t ≠ 0) : recip t = ↑(t⁻¹) := by simp [recip,h]

theorem continuous_recip : Continuous recip := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : t = 0
  · subst t
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,recip_zero]
    have coe : Tendsto ((↑) : ℂ → OnePoint ℂ) (Bornology.cobounded ℂ) (𝓝 ∞) := by
      rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact,Metric.cobounded_eq_cocompact]
      exact tendsto_map.mono_right le_sup_left
    apply (coe.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (recip_of_ne hz).symm
  have he : ContinuousAt (fun z : ℂ => (↑(z⁻¹) : OnePoint ℂ)) t :=
    OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ h)
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with z hz
  exact recip_of_ne hz

def swap (t : OnePoint ℂ) : OnePoint ℂ := t.elim (↑(0 : ℂ)) recip

theorem continuous_swap : Continuous swap := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_,continuous_recip⟩
  rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
  change Tendsto recip (Bornology.cobounded ℂ) (𝓝 (↑(0 : ℂ) : OnePoint ℂ))
  apply (OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  rw [Metric.cobounded_eq_cocompact]
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  exact (recip_of_ne hz).symm

theorem swap_inv : Function.Involutive swap := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact recip_zero
  | coe t =>
    change swap (recip t) = ↑t
    by_cases h : t = 0
    · subst t
      rw [recip_zero]
      rfl
    rw [recip_of_ne h]
    change recip t⁻¹ = _
    rw [recip_of_ne (inv_ne_zero h),inv_inv]

theorem embedding_recip : IsOpenEmbedding recip := by
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    ⟨⟨swap,swap,swap_inv,swap_inv⟩,continuous_swap,continuous_swap⟩
  exact e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def order (D : Set ℂ) (m : ℕ) (z : OnePoint ℂ) : ℤ :=
  if z = ∞ then -(m : ℤ) else if z ∈ OnePoint.some '' D then 1 else 0

def exceptional (D : Set ℂ) : Set (OnePoint ℂ) :=
  insert ∞ (OnePoint.some '' D)

theorem count (D : Set ℂ) (hD : D.Finite) (m : ℕ) (eq : ∑ᶠ z, order D m z = 0) :
    D.ncard = m := by
  let S := hD.toFinset.image OnePoint.some
  have out : (∞ : OnePoint ℂ) ∉ S := by simp [S]
  have sub : Function.support (order D m) ⊆ ↑(insert ∞ S : Finset (OnePoint ℂ)) := by
    intro z hz
    by_contra hn
    have h : z ≠ ∞ ∧ z ∉ OnePoint.some '' D := by
      simpa only [Finset.coe_insert,S,Finset.coe_image,hD.coe_toFinset,mem_insert_iff,not_or] using hn
    exact hz (by simp [order,h.1,h.2])
  have ones : ∑ z ∈ S, order D m z = ∑ _ ∈ S, (1 : ℤ) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have n : z ≠ ∞ := by rintro rfl; exact out hz
    have e : z ∈ OnePoint.some '' D := by
      simpa only [S,Finset.coe_image,hD.coe_toFinset] using (show z ∈ (S : Set (OnePoint ℂ)) from hz)
    simp [order,n,e]
  rw [finsum_eq_sum_of_support_subset _ sub,Finset.sum_insert out,ones] at eq
  simp only [order,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one,S,
    Finset.card_image_of_injective _ OnePoint.coe_injective] at eq
  rw [ncard_eq_toFinset_card _ hD]
  omega

end Schubert.BHol.Sphere
