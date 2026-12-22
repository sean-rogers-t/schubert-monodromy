module

public import Schubert.AnalyticConstant
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.GroupTheory.Perm.Support.Finset.Card

@[expose] public section

/-! # Simultaneous local sections at ordinary points of a special fiber

Separate the indicated points by disjoint neighborhoods and shrink
once so that all the corresponding local sections are defined and
remain distinct.
-/

namespace Schubert.Analytic
open Set Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Local chart inverses are needed only over the designated target set,
which need not itself be open. -/
theorem local_restrict {f : E → B} (s : Set B)
    (h : IsLocalHomeomorphOn f (f ⁻¹' s)) :
    IsLocalHomeomorph (s.restrictPreimage f) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hU,emb⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp h x.val x.property
  exact ⟨_,continuous_subtypeVal.continuousAt.preimage_mem_nhds hU,restrict_openEmbedding s emb⟩

theorem local_sections [T2Space E] {ι : Type*} [Finite ι]
    (f : E → B) (b : B) (U : ι → E) (inj : Function.Injective U)
    (over : ∀ i, f (U i) = b) (charts : IsLocalHomeomorphOn f (Set.range U)) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∃ w : ι → B → E,
      (∀ i, ContinuousOn (w i) V) ∧ (∀ i y, y ∈ V → f (w i y) = y) ∧
      ∀ y ∈ V, Function.Injective (fun i => w i y) := by
  choose e he eq using fun i => charts (U i) (Set.mem_range_self i)
  obtain ⟨D,hD,disj⟩ := (Set.finite_range U).t2_separation
  let V := ⋂ i, (e i).target ∩ (e i).symm ⁻¹' D (U i)
  have mem {y} (hy : y ∈ V) (i) := mem_iInter.mp hy i
  refine ⟨V,isOpen_iInter_of_finite fun i => (e i).symm.isOpen_inter_preimage (hD _).2,?_,
    fun i => (e i).symm,?_,?_,?_⟩
  · apply mem_iInter.mpr
    intro i
    have fy : e i (U i) = b := by rw [← over i,eq i]
    rw [← fy]
    exact ⟨(e i).map_source (he i),by
      rw [mem_preimage,(e i).left_inv (he i)]
      exact (hD _).1⟩
  · exact fun i => (e i).symm.continuousOn.mono fun _ hy => (mem hy i).1
  · intro i y hy
    rw [eq i]
    exact (e i).right_inv (mem hy i).1
  · intro y hy i j eij
    apply inj
    apply disj.elim (Set.mem_range_self i) (Set.mem_range_self j)
    intro hd
    have hm : (e i).symm y ∈ D (U i) := (mem hy i).2
    change (e i).symm y = (e j).symm y at eij
    rw [eij] at hm
    exact disjoint_left.mp hd hm (mem hy j).2

/-- A nonidentity permutation with at least d−2 fixed sheets is a swap. -/
theorem swap_of_fixed {X : Type*} [DecidableEq X] [Finite X] {d : ℕ} (count : Nat.card X = d)
    (σ : Equiv.Perm X) (move : ∃ x, σ x ≠ x) (u : Fin (d-2) → X)
    (inj : Function.Injective u) (fixed : ∀ i, σ (u i) = u i) : σ.IsSwap := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := move
  have ne : σ ≠ 1 := fun e => hx (by rw [e]; rfl)
  have low := Equiv.Perm.one_lt_card_supportFinset_of_ne_one ne
  have disj : Disjoint σ.supportFinset (Finset.univ.image u) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy'
    exact Equiv.Perm.mem_supportFinset_iff.mp hy (fixed i)
  have le := Finset.card_le_univ (σ.supportFinset ∪ Finset.univ.image u)
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_fin,← Nat.card_eq_fintype_card,count] at le
  exact (Equiv.Perm.card_supportFinset_eq_two (f:=σ)).mp (by omega)

end Schubert.Analytic
