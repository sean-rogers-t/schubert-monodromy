module

public import Schubert.BHolDiscBasic

@[expose] public section

/-! # Simultaneous labels over a simple branch value

Pass to the parameter s with base displacement s². The exceptional
point then has the two labels s and -s. All its companions have parameter
s². The labels are distinct for all sufficiently small nonzero s.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology Set
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d) {b : ℂ}

theorem branch_equiv (hb : b ∈ C.D) : Nonempty (Fin d ≃ Option (C.Fiber b)) := by
  let := (C.fin ↑b).fintype
  refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
  rw [Fintype.card_option,← Nat.card_eq_fintype_card]
  simpa only [ite_eq_left hb] using C.size b

def branch_label (x : C.Fiber b) (t : ℂ) : Option (C.Fiber b) → Y
  | none => C.s x.val (-t)
  | some y => C.s y.val (if y = x then t else t^2)

theorem label_pos (x : C.Fiber b) (t : ℂ) :
    C.branch_label x t (some x) = C.s x.val t := by simp [branch_label]

theorem label_center (x y : C.Fiber b) : C.branch_label x 0 (some y) = y.val := by
  simp [branch_label,C.param_center]

theorem label_lim (x y : C.Fiber b) :
    Tendsto (fun t => C.branch_label x t (some y)) (𝓝 0) (𝓝 y.val) := by
  by_cases e : y = x
  · subst y
    simp only [label_pos]
    exact C.tendsto_param x.val
  simp only [branch_label,ite_eq_right e]
  exact (C.tendsto_param y.val).comp (show Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).pow 2)

theorem label_over (x : C.Fiber b) (hx : C.e x.val = 2) (i : Option (C.Fiber b)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), C.p (C.branch_label x t i) = ↑(b + t^2) := by
  have px : C.p x.val = ↑b := x.property
  cases i with
  | none =>
    have lim : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).neg
    filter_upwards [lim.eventually (C.finite _ b px)] with t ht
    simpa only [branch_label,hx,neg_sq] using ht
  | some y =>
    by_cases e : y = x
    · subst y
      simp only [label_pos]
      simpa only [hx] using C.finite _ b px
    have py : C.p y.val = ↑b := y.property
    have ord : C.e y.val = 1 := (C.degree _).resolve_right
      (fun h => e (Subtype.ext (C.unique _ _ (py.trans px.symm) h hx)))
    have lim : Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).pow 2
    filter_upwards [lim.eventually (C.finite _ b py)] with t ht
    simpa only [branch_label,ite_eq_right e,ord,pow_one] using ht

theorem label_split (x : C.Fiber b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.branch_label x t none ≠ C.branch_label x t (some x) := by
  obtain ⟨U,hU,hi⟩ := (C.param x.val).2.2
  have lim : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).neg
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU,
    mem_nhdsWithin_of_mem_nhds (lim hU)] with t hn ht ht' h
  rw [label_pos] at h
  have e : -t = t := hi ht' ht h
  have z : (2 : ℂ) * t = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact e
  exact (mul_ne_zero two_ne_zero hn) z

theorem label_minus_ne [T2Space Y] (x y : C.Fiber b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.branch_label x t none ≠ C.branch_label x t (some y) := by
  by_cases e : x = y
  · subst y
    exact C.label_split x
  have lim : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).neg
  exact eventually_separate ((C.tendsto_param x.val).comp lim) (C.label_lim x y)
    (fun h => e (Subtype.ext h))

theorem label_pair [T2Space Y] (x : C.Fiber b) (i j : Option (C.Fiber b)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.branch_label x t i = C.branch_label x t j → i = j := by
  rcases i with _|y <;> rcases j with _|z
  · exact Eventually.of_forall fun _ _ => rfl
  · exact (C.label_minus_ne x z).mono fun _ h k => (h k).elim
  · exact (C.label_minus_ne x y).mono fun _ h k => (h k.symm).elim
  by_cases e : y = z
  · exact Eventually.of_forall fun _ _ => congrArg some e
  exact (eventually_separate (C.label_lim x y) (C.label_lim x z)
    (fun h => e (Subtype.ext h))).mono fun _ h k => (h k).elim

theorem branch_labels [T2Space Y] (x : C.Fiber b) (hx : C.e x.val = 2)
    (e : Fin d ≃ Option (C.Fiber b)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label (b + t^2) (C.branch_label x t ∘ e) := by
  have aux : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j,
      C.branch_label x t (e i) = C.branch_label x t (e j) → e i = e j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => C.label_pair x (e i) (e j)
  have over : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, C.p (C.branch_label x t (e i)) = ↑(b + t^2) :=
    eventually_all.mpr fun i => C.label_over x hx (e i)
  filter_upwards [aux,over.filter_mono nhdsWithin_le_nhds] with t ht ho
  exact ⟨fun i j h => e.injective (ht i j h),ho⟩

end Schubert.BHol.Cover
