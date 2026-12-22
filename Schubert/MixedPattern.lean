module

public import Schubert.DoubleColor
public import Schubert.BoundaryDegree
public import Schubert.FoldCondition

@[expose] public section

/-! # The two varying rows of a fold

Retain the cyclic balanced coloring. Removing one selected mark in
each of two colors gives different hyperplanes in the space of marks.
Each normal is nonzero at both selected marks. A mark in just the
first hyperplane will be used for the second-order obstruction.
-/

noncomputable section
namespace Schubert.Fold
open Module Matrix Finset Cyclic

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq ι] {a : ι → ℕ}

def Spans (v : ι → α → K) : Prop :=
  ∀ S : Finset ι, S.card = Fintype.card α →
    ∀ w : α → K, (∀ s ∈ S, w ⬝ᵥ v s = 0) → w = 0

omit [Fintype ι] [DecidableEq ι] in
theorem Spans.normal {v : ι → α → K} (hv : Spans v) (S : Finset ι)
    (size : S.card + 1 = Fintype.card α) :
    ∃ w : α → K, ∀ s, w ⬝ᵥ v s = 0 ↔ s ∈ S := by
  classical
  let M : Matrix S α K := Matrix.of fun s j => v s.val j
  have rank := M.mulVecLin.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw [finrank_pi,Fintype.card_coe] at bound
  rw [finrank_pi] at rank
  obtain ⟨w,nw⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (LinearMap.ker M.mulVecLin) by omega)
  have zero (s : ι) (hs : s ∈ S) : w.val ⬝ᵥ v s = 0 := by
    rw [dotProduct_comm]
    exact congrFun (LinearMap.mem_ker.mp w.property) ⟨s,hs⟩
  refine ⟨w.val,fun s => ⟨?_,zero s⟩⟩
  intro hs
  by_contra miss
  apply nw
  apply Subtype.ext
  apply hv (insert s S) (by rw [card_insert_of_notMem miss,size])
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact hs
  · exact zero t ht

structure Pattern (K α β : Type*) [Field K] [Fintype α] [Fintype β] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) where
  color : ∀ s, Fin (a s) ↪ β
  p : β
  q : β
  i : ι
  j : ι
  sizes : ∀ b, (row color b).card = Fintype.card α
  exchange : Exchange color (Fintype.card α) p q i j
  v : ι → α → K
  marks : ∀ s, v s ≠ 0
  spans : Spans v
  A : Matrix β α K
  first : ∀ s, (A *ᵥ v s) p = 0 ↔ s ∈ (row color p).erase i
  second : ∀ s, (A *ᵥ v s) q = 0 ↔ s ∈ (row color q).erase j
  rest : ∀ b, b ≠ p → b ≠ q → A b = 0

theorem pattern_exists (K α β : Type*) [Field K] [Infinite K] [Fintype α] [Fintype β]
    (hk : 0 < Fintype.card α) (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (large : ¬ Boundary.Small (Fintype.card α) (Fintype.card β) a) :
    Nonempty (Pattern K α β a) := by
  classical
  obtain ⟨color,bal⟩ := balanced β a cap total
  obtain ⟨many,few⟩ := not_or.mp large
  obtain ⟨p,q,i,j,h⟩ := Cyclic.exchange color bal pos (by omega) (by omega)
  obtain ⟨v,nv,hv⟩ := general_position K α ι hk
  have spans : Spans v := by
    intro S size w zero
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)).symm
    exact hv (e.toEmbedding.trans (Function.Embedding.subtype _)) w
      (fun r => zero _ (e r).property)
  obtain ⟨u,hu⟩ := spans.normal ((row color p).erase i) (by rw [h.left_size]; omega)
  obtain ⟨w,hw⟩ := spans.normal ((row color q).erase j) (by rw [h.right_size]; omega)
  let A : Matrix β α K := Matrix.of fun b r => if b = p then u r else if b = q then w r else 0
  refine ⟨color,p,q,i,j,row_card color bal,h,v,nv,spans,A,?_,?_,?_⟩
  · intro s
    simpa [A,mulVec] using hu s
  · intro s
    simpa [A,mulVec,h.colors.symm] using hw s
  · intro b bp bq
    funext r
    simp [A,bp,bq]

namespace Pattern
variable (P : Pattern K α β a)

theorem first_ne {s : ι} (hs : s = P.i ∨ s = P.j) : (P.A *ᵥ P.v s) P.p ≠ 0 := by
  intro z
  obtain ⟨hi,hj⟩ := P.exchange.avoid _ (mem_union_left _ ((P.first _).mp z))
  exact hs.elim hi hj

theorem second_ne {s : ι} (hs : s = P.i ∨ s = P.j) : (P.A *ᵥ P.v s) P.q ≠ 0 := by
  intro z
  obtain ⟨hi,hj⟩ := P.exchange.avoid _ (mem_union_right _ ((P.second _).mp z))
  exact hs.elim hi hj

theorem separator :
    ∃ h : α → K, (P.A *ᵥ h) P.p = 0 ∧ (P.A *ᵥ h) P.q ≠ 0 := by
  have sub : ¬ (row P.color P.p).erase P.i ⊆ (row P.color P.q).erase P.j := fun e =>
    P.exchange.distinct (eq_of_subset_of_card_le e
      (P.exchange.right_size.trans P.exchange.left_size.symm).le)
  obtain ⟨t,ht,mt⟩ := not_subset.mp sub
  exact ⟨P.v t,(P.first _).mpr ht,fun eq => mt ((P.second _).mp eq)⟩

end Pattern
end Schubert.Fold
