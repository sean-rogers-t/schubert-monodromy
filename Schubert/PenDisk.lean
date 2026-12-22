module

public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The disk at simple ramification

The map `s ↦ (b + s², A s)` gives a genuine open chart of the incidence space.
Compactness gives an embedding on a closed disk. On its interior we identify
the range using the complete fiber description and separation from the other sheets.
-/

noncomputable section

namespace Schubert.PenDisk

open Topology Filter Set

variable {D : Type*} [TopologicalSpace D] [T2Space D]

/-- Simultaneously separate a point from finitely many graphs.
Continuity of each section is needed only at the center. -/
private theorem separate {ι : Type*} [Finite ι] (b : ℂ) (a : D) (W : ι → ℂ → D)
    (hne : ∀ i, a ≠ W i b) (cw : ∀ i, ContinuousAt (W i) b) :
    ∃ V : Set (ℂ × D), IsOpen V ∧ (b, a) ∈ V ∧ ∀ p ∈ V, ∀ i, p.2 ≠ W i p.1 := by
  have ev : ∀ᶠ p : ℂ × D in 𝓝 (b, a), ∀ i, p.2 ≠ W i p.1 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨S, T, hS, hT, hd⟩ := t2_separation_nhds (hne i)
    have cs : ContinuousAt Prod.snd (b, a) := continuous_snd.continuousAt
    have ct : ContinuousAt (W i ∘ Prod.fst) (b, a) :=
      (cw i).comp continuous_fst.continuousAt
    filter_upwards [cs.preimage_mem_nhds hS, ct.preimage_mem_nhds hT] with p hs ht
    exact fun e => Set.disjoint_left.mp hd hs (show p.2 ∈ T by rw [e]; exact ht)
  obtain ⟨V, hV, op, mem⟩ := mem_nhds_iff.mp ev
  exact ⟨V, op, mem, fun _ => @hV _⟩

/-- Both square roots stay on the parameter disk. -/
private theorem roots {r : ℝ} {b t : ℂ} (hr : 0 < r) (ht : ‖t - b‖ < r ^ 2) :
    ∃ s ∈ Metric.ball (0 : ℂ) r, -s ∈ Metric.ball (0 : ℂ) r ∧ b + s ^ 2 = t := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t - b) (n := 2) zero_lt_two
  rw [← hs, norm_pow, sq_lt_sq₀ (norm_nonneg _) hr.le] at ht
  exact ⟨s, by simpa [Metric.mem_ball] using ht, by simpa [Metric.mem_ball] using ht,
    by rw [hs, add_sub_cancel]⟩

/-- A two-sheet square-root parametrization, complete up to finitely many
other sheets, gives an open embedding of a neighborhood of the origin. -/
theorem embed {d : ℕ} (R : ℂ → D → Prop) (b : ℂ) (A : ℂ → D)
    (W : Fin (d - 2) → ℂ → D)
    (h : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt A s ∧ (s ≠ 0 → A s ≠ A (-s)) ∧
      (∀ i, A s ≠ W i (b + s ^ 2)) ∧
      (∀ x, R (b + s ^ 2) x ↔ x = A s ∨ x = A (-s) ∨ ∃ i, x = W i (b + s ^ 2)))
    (cw : ∀ i, ContinuousAt (W i) b) :
    ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧
      ∃ hU : ∀ s : U, R (b + s.val ^ 2) (A s.val),
        IsOpenEmbedding (fun s : U =>
          (⟨(b + s.val ^ 2, A s.val), hU s⟩ : {p : ℂ × D // R p.1 p.2})) := by
  let X := {p : ℂ × D // R p.1 p.2}
  let g (s : ℂ) := (b + s ^ 2, A s)
  have cb : Continuous (fun s : ℂ => b + s ^ 2) := continuous_const.add (continuous_id.pow 2)
  have h0 := h.self_of_nhds
  obtain ⟨V, op, mem, hV⟩ := separate b (A 0) W (fun i => by simpa using h0.2.2.1 i) cw
  have cg0 : ContinuousAt g 0 := cb.continuousAt.prodMk h0.1
  have near : ∀ᶠ s in 𝓝 (0 : ℂ), g s ∈ V :=
    cg0.preimage_mem_nhds (op.mem_nhds (by simpa [g] using mem))
  obtain ⟨r, hr, disk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.and near)
  let K := Metric.closedBall (0 : ℂ) r
  let U := Metric.ball (0 : ℂ) r
  have sub : U ⊆ K := Metric.ball_subset_closedBall
  have hg (s : ℂ) (hs : s ∈ K) : R (b + s ^ 2) (A s) :=
    ((disk hs).1.2.2.2 _).mpr (.inl rfl)
  let F : K → X := fun s => ⟨g s.val, hg _ s.property⟩
  have cg : ContinuousOn g K := fun _ hs =>
    (cb.continuousAt.prodMk (disk hs).1.1).continuousWithinAt
  have cf : Continuous F := cg.domRestrict.subtype_mk _
  have inj : Function.Injective F := by
    intro s t he
    have e : (b + s.val ^ 2, A s.val) = (b + t.val ^ 2, A t.val) := congrArg Subtype.val he
    have sq : s.val ^ 2 = t.val ^ 2 := add_left_cancel (congrArg Prod.fst e)
    apply Subtype.ext
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with ht | ht
    · exact ht
    · by_cases sz : s.val = 0
      · rw [sz] at ht ⊢
        symm
        simpa using ht
      · have neg : -s.val = t.val := neg_eq_iff_eq_neg.mpr ht
        exact ((disk s.property).1.2.1 sz
          ((congrArg Prod.snd e).trans (congrArg A neg.symm))).elim
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : IsEmbedding F := (cf.isClosedEmbedding inj).isEmbedding
  let f := F ∘ Set.inclusion sub
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hr, fun s => hg _ (sub s.property), ?_⟩
  change IsOpenEmbedding f
  refine ⟨hf.comp (IsEmbedding.inclusion sub), ?_⟩
  have eq : Set.range f = Subtype.val ⁻¹' (V ∩ {p : ℂ × D | ‖p.1 - b‖ < r ^ 2}) := by
    ext p
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(disk (sub s.property)).2, ?_⟩
      change ‖b + s.val ^ 2 - b‖ < r ^ 2
      rw [add_sub_cancel_left, norm_pow, sq_lt_sq₀ (norm_nonneg _) hr.le]
      simpa using Metric.mem_ball.mp s.property
    · rintro ⟨hv, hl⟩
      obtain ⟨s, sm, nm, hb⟩ := roots (t := p.val.1) (b := b) hr hl
      have hp : R (b + s ^ 2) p.val.2 := by rw [hb]; exact p.property
      rcases ((disk (sub sm)).1.2.2.2 _).mp hp with he | he | ⟨i, he⟩
      · exact ⟨⟨s, sm⟩, Subtype.ext (Prod.ext hb he.symm)⟩
      · have hn : b + (-s) ^ 2 = p.val.1 := by rwa [neg_sq]
        exact ⟨⟨-s, nm⟩, Subtype.ext (Prod.ext hn he.symm)⟩
      · exact (hV _ hv i (by rwa [hb] at he)).elim
  rw [eq]
  exact (op.inter (isOpen_lt (continuous_fst.sub continuous_const).norm
    continuous_const)).preimage continuous_subtypeVal

/-- Every remaining section is itself a chart through the branch fiber. -/
theorem ordinary {d : ℕ} (R : ℂ → D → Prop) (b : ℂ) (A : ℂ → D)
    (W : Fin (d - 2) → ℂ → D)
    (h : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt A s ∧ (s ≠ 0 → A s ≠ A (-s)) ∧
      (∀ i, A s ≠ W i (b + s ^ 2)) ∧
      (∀ x, R (b + s ^ 2) x ↔ x = A s ∨ x = A (-s) ∨ ∃ i, x = W i (b + s ^ 2)))
    (cw : ∀ i, ∀ᶠ t in 𝓝 b, ContinuousAt (W i) t ∧ R t (W i t))
    (hi : Function.Injective (fun i => W i b)) (j : Fin (d - 2)) :
    ∃ U : Set ℂ, IsOpen U ∧ b ∈ U ∧
      ∃ hU : ∀ t : U, R t.val (W j t.val),
        IsOpenEmbedding (fun t : U =>
          (⟨(t.val, W j t.val), hU t⟩ : {p : ℂ × D // R p.1 p.2})) := by
  let X := {p : ℂ × D // R p.1 p.2}
  have h0 := h.self_of_nhds
  obtain ⟨V, op, mem, hV⟩ := separate b (W j b)
    (fun i : {i // i ≠ j} => W i.val) (fun i => hi.ne i.property.symm)
    (fun i => (cw i.val).self_of_nhds.1)
  obtain ⟨S, T, os, ot, ms, mt, hd⟩ :=
    t2_separation (show A 0 ≠ W j b by simpa using h0.2.2.1 j)
  have near : ∀ᶠ s in 𝓝 (0 : ℂ), A s ∈ S := h0.1.preimage_mem_nhds (os.mem_nhds ms)
  obtain ⟨r, hr, disk⟩ := Metric.mem_nhds_iff.mp (h.and near)
  have cg : ContinuousAt (fun t => (t, W j t)) b :=
    continuousAt_id.prodMk (cw j).self_of_nhds.1
  have gr : ∀ᶠ t in 𝓝 b, (t, W j t) ∈ V ∧ W j t ∈ T := by
    exact inter_mem (cg.preimage_mem_nhds (op.mem_nhds mem))
      ((cw j).self_of_nhds.1.preimage_mem_nhds (ot.mem_nhds mt))
  have bd : ∀ᶠ t in 𝓝 b, ‖t - b‖ < r ^ 2 := by
    simpa [Filter.Eventually, Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds b (pow_pos hr 2)
  obtain ⟨U, hu, ou, mu⟩ := mem_nhds_iff.mp ((cw j).and (gr.and bd))
  have hg (t : U) : R t.val (W j t.val) := (hu t.property).1.2
  let f : U → X := fun t => ⟨(t.val, W j t.val), hg t⟩
  have cg' : ContinuousOn (fun t => (t, W j t)) U := fun _ ht =>
    (continuousAt_id.prodMk (hu ht).1.1).continuousWithinAt
  have cf : Continuous f := cg'.domRestrict.subtype_mk _
  have cp : Continuous (fun p : X => p.val.1) := continuous_subtypeVal.fst
  refine ⟨U, ou, mu, hg, ?_⟩
  change IsOpenEmbedding f
  refine ⟨IsEmbedding.of_comp cf cp IsEmbedding.subtypeVal, ?_⟩
  have eq : Set.range f = Subtype.val ⁻¹' (V ∩ (U ×ˢ T)) := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(hu t.property).2.1.1, t.property, (hu t.property).2.1.2⟩
    · rintro ⟨hv, ht, hx⟩
      obtain ⟨s, sm, nm, hb⟩ := roots hr (hu ht).2.2
      have hp : R (b + s ^ 2) p.val.2 := by rw [hb]; exact p.property
      rcases ((disk sm).1.2.2.2 _).mp hp with he | he | ⟨i, he⟩
      · exact (Set.disjoint_left.mp hd (disk sm).2 (he ▸ hx)).elim
      · exact (Set.disjoint_left.mp hd (disk nm).2 (he ▸ hx)).elim
      · rw [hb] at he
        by_cases e : i = j
        · subst i
          exact ⟨⟨p.val.1, ht⟩, Subtype.ext (Prod.ext rfl he.symm)⟩
        · exact (hV _ hv ⟨i, e⟩ he).elim
  rw [eq]
  exact (op.inter (ou.prod ot)).preimage continuous_subtypeVal

end Schubert.PenDisk
