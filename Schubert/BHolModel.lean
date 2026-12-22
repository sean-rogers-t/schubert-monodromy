module

public import Schubert.BHolNormalize

@[expose] public section

/-! # Realizing a special Schubert pencil as a normalized analytic cover -/

noncomputable section
namespace Schubert.BHol
open Set Filter Topology Module OneInput PenFlag BGen BVal
open scoped Classical OnePoint

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

/-- Each parametrization is an analytic reparametrization of the disc on
the actual incidence, with invertible derivative. -/
structure Model (P : Flag ℂ α β a i) (C : Cover (Total P) d) : Prop where
  line : ∃ L : Line P, C.p = L.l.symm ∘ projection P
  degree : C.e = index
  branching : C.D.ncard = (branchValues P).ncard
  disks : ∀ y, ∃ (D : Disk y (index y)) (u : Change), C.s y = D.Y ∘ u.g

omit [Fintype ι] in
theorem adapted_chart (L : Line P) (y : Total P) (D : Disk y (index y)) :
    ∃ u : Change, Normal (L.l.symm ∘ projection P ∘ D.Y ∘ u.g)
      (L.l.symm (projection P y)) (index y) := by
  have hn : 0 < index y := by unfold index; split <;> decide
  obtain ⟨A,B,C,E,det,par⟩ := fractional L D.g D.affine
  obtain ⟨u,finite,infinite⟩ := normalize A B C E hn det
  have h0 := D.param.self_of_nhds
  rw [D.atZero,zero_pow hn.ne'] at h0
  have z : L.l.symm (projection P y) = frac A C := by rw [h0,par]; simp
  have eq : ∀ᶠ t in 𝓝 (0:ℂ), L.l.symm (projection P (D.Y (u.g t))) =
      frac (A+u.g t^index y*B) (C+u.g t^index y*E) := by
    filter_upwards [u.near.eventually D.param] with t ht
    rw [ht,par]
  rw [z]
  refine ⟨u,fun c hc => ?_,fun hc => ?_⟩
  · filter_upwards [eq,finite c hc] with s h e
    exact h.trans e
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds,infinite hc] with s h e
  exact h.trans e

theorem model (H : PencilTheorem P d)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (T : Set (Total P)) (hT : T.Finite) :
    ∃ C : Cover (Total P) d, Model P C ∧ ∀ y ∈ T, C.p y ≠ ∞ := by
  obtain ⟨e₀⟩ := H.line
  let := Infinite.of_injective (fun t : ℂ => e₀ t) (e₀.injective.comp OnePoint.coe_injective)
  obtain ⟨b,hb⟩ := (H.finite.union (hT.image (projection P))).exists_notMem
  obtain ⟨L,rfl⟩ := line_at P b
  have good : L.l ∞ ∉ branchValues P := fun h => hb (.inl h)
  let p := L.l.symm ∘ projection P
  let K := fun t : ℂ => L.l t
  let R := K ⁻¹' branchValues P
  have ii : Function.Injective K := L.l.injective.comp OnePoint.coe_injective
  have inj : branchValues P ⊆ Set.range K := by
    intro z hz
    obtain ⟨t,rfl⟩ := L.l.surjective z
    induction t using OnePoint.rec with
    | infty => exact False.elim (good hz)
    | coe t => exact ⟨t,rfl⟩
  have fiber (b : OnePoint ℂ) : p ⁻¹' {b} = projection P ⁻¹' {L.l b} := by
    ext y
    exact L.l.symm_apply_eq
  have ord (y : Total P) (h : p y = ∞) : index y = 1 := by
    have o : y ∉ ram P := by
      intro bad
      exact good ((H.branch_iff _).mpr ⟨y,L.l.symm_apply_eq.mp h,bad⟩)
    rw [index,ite_eq_right o]
  have dbl (y : Total P) : index y = 2 ↔ y ∈ ram P := by simp [index]
  let D (y) := Classical.choice (disk_index H cap total y)
  choose u laws using fun y => adapted_chart L y (D y)
  have fin (b) : (p ⁻¹' {b}).Finite := by
    rw [fiber]
    exact Set.finite_coe_iff.mp (H.fiber_size _).1
  have size : Nat.card (p ⁻¹' {∞}) = d := by
    rw [fiber]
    simpa only [ite_eq_right good,add_zero] using (H.fiber_size (L.l ∞)).2
  let := (fin ∞).fintype
  let v : Fin d ≃ ↥(p ⁻¹' {∞}) := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,size])).symm
  obtain ⟨z,hz⟩ := H.onto (L.l ∞)
  have pos : 0 < d := size ▸ Nat.card_pos_iff.mpr
    ⟨⟨⟨z,L.l.symm_apply_eq.mpr hz⟩⟩,inferInstance⟩
  refine ⟨⟨p,fun y => (D y).Y ∘ (u y).g,index,R,v,pos,
    L.l.symm.continuous.comp (continuous_projection P),?_,?_,fun y => (laws y).1,?_,ord,
    H.finite.preimage ii.injOn,fin,?_,?_,?_⟩,?_,?_⟩
  · exact fun y => (param_of_open (D y).op (D y).mem (D y).emb (D y).atZero).comp
      (u y).zero (u y).an (u y).ne
  · intro y; unfold index; split <;> simp
  · intro y h
    have he := (laws y).2 h
    simpa only [ord _ h,pow_one,Function.comp_apply,p] using he
  · intro t
    rw [fiber]
    exact (H.fiber_size (K t)).2
  · intro t
    change K t ∈ branchValues P ↔ _
    rw [H.branch_iff]
    exact exists_congr (fun y => and_congr L.l.symm_apply_eq.symm (dbl y).symm)
  · intro y z he hy hz
    exact (ram_bij H).injOn ((dbl y).mp hy) ((dbl z).mp hz) (L.l.symm.injective he)
  · exact ⟨⟨L,rfl⟩,rfl,Set.ncard_preimage_of_injective_subset_range ii inj,fun y => ⟨D y,u y,rfl⟩⟩
  intro y hy he
  exact hb (.inr ⟨y,hy,L.l.symm_apply_eq.mp he⟩)

end Schubert.BHol
