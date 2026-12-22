module

public import Schubert.BDiffPolyBasic

@[expose] public section

/-! # Filling the removable singularities of scalar traces

The traces determine the values of the functions on ordinary fibers.
Filling in the finite exceptional set leaves the germ at infinity unchanged.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology
open scoped Classical

variable {D : Set ℂ} {r : ℕ}

private theorem misses (hd : D.Finite) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ D := by
  have h : (D \ {x})ᶜ ∈ 𝓝 x :=
    (hd.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with z hz hzx he
  exact hz ⟨he,hzx⟩

theorem poly_ext_off_finite (hd : D.Finite) {u v : poly r}
    (h : ∀ b ∉ D, u.val b = v.val b) : u = v := by
  apply Subtype.ext
  funext b
  exact tendsto_nhds_unique_of_eventuallyEq
    (u.property.1 b).continuousAt.continuousWithinAt
    (v.property.1 b).continuousAt.continuousWithinAt
    ((misses hd b).mono h)

theorem fill_poly (hd : D.Finite) (g : ℂ → ℂ) (a : ∀ b ∉ D, AnalyticAt ℂ g b)
    (e : ∀ b ∈ D, Extends (fun t => g (b+t))) (h : Growth r g) :
    ∃ u : poly r, ∀ b ∉ D, u.val b = g b := by
  unfold Extends at e
  choose w hw he using e
  let G := fun b => if hb : b ∈ D then w b hb 0 else g b
  have eq (b) (hb : b ∉ D) : G b = g b := dite_eq_right hb
  have an (b : ℂ) : AnalyticAt ℂ G b := by
    by_cases hb : b ∈ D
    · have s : AnalyticAt ℂ (fun t : ℂ => t-b) b := analyticAt_id.fun_sub analyticAt_const
      have st : Tendsto (fun t : ℂ => t-b) (𝓝 b) (𝓝 0) := by
        simpa only [sub_self] using s.continuousAt.tendsto
      apply ((hw b hb).comp_of_eq s (sub_self b)).congr
      filter_upwards [eventually_nhdsWithin_iff.mp (misses hd b),
        st.eventually (eventually_nhdsWithin_iff.mp (he b hb))] with t ht heq
      rw [Function.comp_apply]
      by_cases et : t = b
      · subst t
        rw [sub_self]
        simp only [G,dite_eq_left hb]
      rw [eq t (ht et)]
      simpa only [add_sub_cancel] using (heq (sub_ne_zero.mpr et)).symm
    apply (a b hb).congr
    filter_upwards [hd.isClosed.isOpen_compl.mem_nhds hb] with t ht
    exact (eq _ ht).symm
  refine ⟨⟨G,an,?_⟩,eq⟩
  obtain ⟨v,hv,ev⟩ := h
  refine ⟨v,hv,?_⟩
  filter_upwards [misses (hd.image Inv.inv) 0,ev] with t ht heq
  have ne : t⁻¹ ∉ D := fun ht' => ht ⟨t⁻¹,ht',inv_inv _⟩
  rw [eq _ ne]
  exact heq

end Schubert.BHol
