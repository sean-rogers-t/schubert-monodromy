module

public import Schubert.BCellCWCoordinates

@[expose] public section

/-! # Finite classical CW complexes in dimension at most two

A finite surface decomposition gives a Mathlib CW structure on the entire
space. Its cell indices in dimensions zero, one and two are exactly the
input types, and all higher cells are absent.
-/

noncomputable section
namespace Schubert.BCell
open Metric Set Topology Filter
variable {X V E F : Type} [TopologicalSpace X] (C : Cells X V E F)

namespace CW

theorem unique_index {z : X} : ∀ (n : ℕ) (i : Index V E F n) (m : ℕ) (j : Index V E F m),
    z ∈ chart C n i '' ball 0 1 → z ∈ chart C m j '' ball 0 1 →
    (⟨n,i⟩ : Σ k, Index V E F k) = ⟨m,j⟩
  | 0, i, 0, j, h, k => by
    erw [open_zero,mem_singleton_iff] at h k
    exact congrArg (Sigma.mk 0) (C.vertex_inj (h.symm.trans k))
  | 0, i, 1, j, h, k => by
    erw [open_zero,mem_singleton_iff] at h
    erw [open_one] at k
    obtain ⟨x,hx,e⟩ := k
    exact (C.edge_ne_vertex j x hx i (e.trans h)).elim
  | 0, i, 2, j, h, k => by
    erw [open_zero,mem_singleton_iff] at h
    erw [open_two] at k
    obtain ⟨x,hx,e⟩ := k
    exact (C.face_ne_vertex j x hx i (e.trans h)).elim
  | 1, i, 0, j, h, k => by
    erw [open_zero,mem_singleton_iff] at k
    erw [open_one] at h
    obtain ⟨x,hx,e⟩ := h
    exact (C.edge_ne_vertex i x hx j (e.trans k)).elim
  | 1, i, 1, j, h, k => by
    erw [open_one] at h k
    obtain ⟨x,hx,e⟩ := h
    obtain ⟨y,hy,g⟩ := k
    exact congrArg (Sigma.mk 1) (C.edge_inj i j x hx y hy (e.trans g.symm)).1
  | 1, i, 2, j, h, k => by
    erw [open_one] at h
    erw [open_two] at k
    obtain ⟨x,hx,e⟩ := h
    obtain ⟨y,hy,g⟩ := k
    exact (C.face_ne_edge j y hy i x hx (g.trans e.symm)).elim
  | 2, i, 0, j, h, k => by
    erw [open_zero,mem_singleton_iff] at k
    erw [open_two] at h
    obtain ⟨x,hx,e⟩ := h
    exact (C.face_ne_vertex i x hx j (e.trans k)).elim
  | 2, i, 1, j, h, k => by
    erw [open_two] at h
    erw [open_one] at k
    obtain ⟨x,hx,e⟩ := h
    obtain ⟨y,hy,g⟩ := k
    exact (C.face_ne_edge i x hx j y hy (e.trans g.symm)).elim
  | 2, i, 2, j, h, k => by
    erw [open_two] at h k
    obtain ⟨x,hx,e⟩ := h
    obtain ⟨y,hy,g⟩ := k
    exact congrArg (Sigma.mk 2) (C.face_inj i j x hx y hy (e.trans g.symm)).1
  | _ + 3, i, _, _, _, _ => Empty.elim i
  | _, _, _ + 3, j, _, _ => Empty.elim j

theorem disjoint :
    (univ : Set (Σ n, Index V E F n)).PairwiseDisjoint
      (fun ni => chart C ni.1 ni.2 '' ball 0 1) := by
  rw [pairwiseDisjoint_iff]
  rintro ⟨n,i⟩ _ ⟨m,j⟩ _ ⟨z,h,k⟩
  exact unique_index C n i m j h k

theorem attaches : ∀ n i, MapsTo (chart C n i) (sphere 0 1)
    (⋃ (m : ℕ) (_ : m < n) (j : Index V E F m), chart C m j '' closedBall 0 1)
  | 0, _, x, hx => by
    rw [mem_sphere,Subsingleton.elim x 0,dist_self] at hx
    exact (zero_ne_one hx).elim
  | 1, i, x, hx => by
    have hx' : one x ∈ sphere 0 1 := by
      rw [← one_zero,← one.image_sphere]
      exact mem_image_of_mem _ hx
    obtain ⟨v,hv⟩ := C.edge_boundary i _ hx'
    exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨zero_lt_one,mem_iUnion.mpr
      ⟨v,0,mem_closedBall_self zero_le_one,hv⟩⟩⟩
  | 2, i, x, hx => by
    have hx' : two x ∈ sphere 0 1 := by
      rw [← two_zero,← two.image_sphere]
      exact mem_image_of_mem _ hx
    rcases C.face_boundary i _ hx' with ⟨v,hv⟩|⟨e,he⟩
    · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr
        ⟨v,0,mem_closedBall_self zero_le_one,hv⟩⟩⟩
    refine mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨e,?_⟩⟩⟩
    rw [closed_one]
    exact image_mono ball_subset_closedBall he
  | _ + 3, i, _, _ => Empty.elim i

theorem covers :
    ⋃ (n : ℕ) (j : Index V E F n), chart C n j '' closedBall 0 1 = univ := by
  rw [eq_univ_iff_forall]
  intro z
  rw [mem_iUnion₂]
  rcases C.covered z with ⟨v,hv⟩|⟨e,he⟩|⟨f,hf⟩
  · exact ⟨0,v,0,mem_closedBall_self zero_le_one,hv⟩
  · refine ⟨1,e,?_⟩
    rw [closed_one]
    exact image_mono ball_subset_closedBall he
  · refine ⟨2,f,?_⟩
    rw [closed_two]
    exact image_mono ball_subset_closedBall hf

theorem eventually_empty (V E F : Type) :
    ∀ᶠ n in atTop, IsEmpty (Index V E F n) :=
  eventually_atTop.mpr ⟨3,fun n hn => high V E F n hn⟩

end CW

namespace Cells
variable [Finite V] [Finite E] [Finite F]

/-- A Mathlib CW structure on the given topological space. -/
@[instance_reducible]
def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite univ (CW.Index V E F) (CW.partialChart C) (CW.eventually_empty V E F)
    (CW.finite V E F) (CW.source_eq C) (CW.continuous_chart C) (CW.continuous_symm C)
    (CW.disjoint C) (CW.attaches C) (CW.covers C)

theorem finite_cw :
    letI := C.cw
    CWComplex.Finite (univ : Set X) :=
  CWComplex.finite_mkFinite univ (CW.Index V E F) (CW.partialChart C) (CW.eventually_empty V E F)
    (CW.finite V E F) (CW.source_eq C) (CW.continuous_chart C) (CW.continuous_symm C)
    (CW.disjoint C) (CW.attaches C) (CW.covers C)

theorem high_cw :
    letI := C.cw
    ∀ n : ℕ, 2 < n → IsEmpty (_root_.Topology.CWComplex.cell (univ : Set X) n) :=
  CW.high V E F

theorem euler_cw :
    letI := C.cw
    (∑ n ∈ Finset.range 3, (-1 : ℤ)^n * Nat.card (_root_.Topology.CWComplex.cell (univ : Set X) n)) =
      (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  change (∑ n ∈ Finset.range 3, (-1 : ℤ)^n * Nat.card (CW.Index V E F n)) = _
  simp [Finset.sum_range_succ,CW.Index,sub_eq_add_neg]

end Cells
end Schubert.BCell
