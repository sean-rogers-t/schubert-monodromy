module

public import Schubert.Augmented
public import Schubert.Branch

@[expose] public section

/-!
# A transverse coordinate of the raw equation matrix

The marks span. Thus a right kernel vector supported only on the
tensor columns would be zero. Any nonzero component on an equation
column can be paired with an entry of the corresponding active block.
-/

namespace Schubert.Augmented
open Matrix Module Framed

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] {a : ι → ℕ}
  (e : (ι × β) ≃ Out α β ι a) (v : ι → α → K) (N : Equations K ι β a)

theorem touches_equation
    (spans : LinearMap.range (Stacked.marks v Finset.univ) = ⊤)
    (x : ι × β → K) (hx : x ≠ 0) (hr : matrix e v N *ᵥ x = 0) :
    ∃ i h, x (e.symm (.inr ⟨i,h⟩)) ≠ 0 := by
  by_contra! hz
  have ortho (i : ι) (r : β) :
      v i ⬝ᵥ (fun t => x (e.symm (.inl (t,r)))) = 0 := by
    have he := congrFun hr (i,r)
    change ∑ j, matrix e v N (i,r) j * x j = 0 at he
    rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type] at he
    have hzero : ∀ l : Σ i : ι, Fin (Fintype.card β - a i), x (e.symm (.inr l)) = 0 :=
      fun ⟨i,h⟩ => hz i h
    simpa [entry_left, hzero, ite_mul, dotProduct] using he
  apply hx
  funext j
  obtain ⟨q,rfl⟩ := e.symm.surjective j
  rcases q with ⟨t,r⟩ | ⟨i,h⟩
  · let row := fun l => x (e.symm (.inl (l,r)))
    have mem : Pi.single t (1 : K) ∈ LinearMap.range (Stacked.marks v Finset.univ) := by
      rw [spans]
      exact Submodule.mem_top
    rw [Stacked.marks, Fintype.range_linearCombination] at mem
    have z : Pi.single t (1 : K) ⬝ᵥ row = 0 := by
      refine Submodule.span_induction (p := fun b _ => b ⬝ᵥ row = 0) ?_ (zero_dotProduct _) ?_ ?_ mem
      · rintro _ ⟨l,rfl⟩
        exact ortho l r
      · intro b c _ _ hb hc
        rw [add_dotProduct, hb, hc, add_zero]
      · intro c b _ hb
        rw [smul_dotProduct, hb, smul_zero]
    rw [single_one_dotProduct] at z
    exact z
  · exact hz i h

/-- The deformation varies one coordinate of one equation frame. In
particular it is a line in the ambient polynomial coordinate scheme. -/
theorem transverse_line_with (allowed : ι → β → Prop)
    (spans : LinearMap.range (Stacked.marks v Finset.univ) = ⊤)
    (y : ι × β → K) (active : ∀ i, ∃ r, allowed i r ∧ y (i,r) ≠ 0)
    (hl : y ᵥ* matrix e v N = 0)
    (one : finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1) :
    ∃ i h r, allowed i r ∧ ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      (matrix e v N + t • Matrix.single (i,r) (e.symm (.inr ⟨i,h⟩)) 1).det = t * c := by
  let M := matrix e v N
  have hp : 0 < finrank K (LinearMap.ker M.mulVecLin) := one.symm ▸ Nat.zero_lt_one
  obtain ⟨x,hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hx : x.val ≠ 0 := fun he => hne (Subtype.ext he)
  have hr : M *ᵥ x.val = 0 := x.property
  obtain ⟨i,h,hxj⟩ := touches_equation e v N spans x.val hx hr
  obtain ⟨r, ok, hyr⟩ := active i
  change y (i,r) ≠ 0 at hyr
  let j := e.symm (.inr ⟨i,h⟩)
  refine ⟨i,h,r,ok,Branch.simple_det_of_one_column M (Matrix.single (i,r) j 1) j x.val y
    ?_ one hr hl ?_⟩
  · intro l m hm
    simp [Ne.symm hm]
  · have hm : Matrix.single (i,r) j (1 : K) *ᵥ x.val = Pi.single (i,r) (x.val j) := by
      funext p
      by_cases hpi : p = (i,r)
      · subst p
        simp [mulVec, dotProduct, Matrix.single_apply]
      · simp [mulVec, dotProduct, hpi, Ne.symm hpi]
    rw [hm, dotProduct_single]
    exact mul_ne_zero hyr hxj

theorem transverse_line
    (spans : LinearMap.range (Stacked.marks v Finset.univ) = ⊤)
    (y : ι × β → K) (active : ∀ i, (fun r => y (i,r)) ≠ 0)
    (hl : y ᵥ* matrix e v N = 0)
    (one : finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1) :
    ∃ i h r, ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      (matrix e v N + t • Matrix.single (i,r) (e.symm (.inr ⟨i,h⟩)) 1).det = t * c := by
  have live (i : ι) : ∃ r, True ∧ y (i,r) ≠ 0 := by
    obtain ⟨r,h⟩ := Function.ne_iff.mp (active i)
    exact ⟨r,trivial,h⟩
  obtain ⟨i,h,r,_,test⟩ := transverse_line_with e v N (fun _ _ => True) spans y live hl one
  exact ⟨i,h,r,test⟩

end Schubert.Augmented
