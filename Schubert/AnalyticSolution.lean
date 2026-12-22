module

public import Schubert.AnalyticUnpivot

@[expose] public section

/-! # Local sections of the actual solution relation from a graph inverse -/

noncomputable section
namespace Schubert.Analytic
open FrameMap FrameInputs Intrinsic Reindex Module Filter Topology

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- For any transverse unframed solution of a given tuple of full
input frames, produce a local section in actual, independent columns.
The parameter family need only be continuous near the chosen point.
No rank assumption on other input frames is needed. -/
theorem solution_section (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (inverse : ∀ z : SFrame ℂ α β a, Function.Bijective (differential z) →
      ∃ e : OpenPartialHomeomorph (SFrame ℂ α β a)
        (Target ℂ α β (fun i => Fintype.card β - a i)),
        z ∈ e.source ∧ FrameMap.forget = ⇑e)
    {T : Type*} [TopologicalSpace T] (t₀ : T)
    (y : T → Target ℂ α β (fun i => Fintype.card β - a i))
    (cont : ∀ᶠ t in 𝓝 t₀, ContinuousAt y t)
    (inj : ∀ i, Function.Injective (frame (y t₀) i))
    (H : Submodule ℂ (Ambient ℂ α β)) (dim : finrank ℂ H = Fintype.card α)
    (lines : ∀ i, finrank ℂ (H ⊓ planes (y t₀) i : Submodule ℂ _) = 1)
    (reg : Regular H (planes (y t₀))) :
    ∃ F : T → ((α → ℂ) →ₗ[ℂ] Ambient ℂ α β),
      (∀ t, Function.Injective (F t)) ∧ LinearMap.range (F t₀) = H ∧
        ∀ᶠ t in 𝓝 t₀, (∀ c, ContinuousAt (fun s => F s c) t) ∧
          ∀ i, Meets (LinearMap.range (F t)) (planes (y t) i) := by
  obtain ⟨p,q,z,hz,hG,marks,bij⟩ := solution_pivot cap total (y t₀) inj H dim lines reg
  obtain ⟨e,hsource,he⟩ := inverse z bij
  let u := fun t => rearrange (y t) p q
  let w := fun t => e.symm (u t)
  have hu : u t₀ = e z := hz.symm.trans (congrFun he z)
  have hw : w t₀ = z := by unfold w; rw [hu,e.left_inv hsource]
  have cu : ∀ᶠ t in 𝓝 t₀, ContinuousAt u t :=
    cont.mono fun _ h => (continuous_rearrange p q).continuousAt.comp h
  have mem : ∀ᶠ t in 𝓝 t₀, u t ∈ e.target :=
    cu.self_of_nhds.preimage_mem_nhds (e.open_target.mem_nhds (hu.symm ▸ e.map_source hsource))
  have cw : ∀ᶠ t in 𝓝 t₀, ContinuousAt w t :=
    (cu.and mem).mono fun _ h => (e.continuousAt_symm h.2).comp h.1
  have mv : ∀ᶠ t in 𝓝 t₀, ∀ i, (w t).2.1 i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have c : ContinuousAt (fun t => (w t).2.1 i) t₀ :=
      (continuous_apply i).continuousAt.comp cw.self_of_nhds.snd.fst
    exact c.eventually_ne (by rw [hw]; exact marks i)
  refine ⟨fun t => unpivot p (w t),fun _ => unpivot_inj _ _,?_,?_⟩
  · apply Submodule.map_injective_of_injective (f := (Reindex.rows ℂ p).toLinearMap)
      (Reindex.rows ℂ p).injective
    exact (unpivot_graph p (w t₀)).trans ((congrArg graph hw).trans hG.symm)
  · filter_upwards [mem,cw,mv] with t ht ct mt
    refine ⟨fun c => (continuous_unpivot p c).continuousAt.comp ct,?_⟩
    exact unpivot_meets p q (y t) (w t) (by rw [he]; exact e.right_inv ht) mt

end Schubert.Analytic
