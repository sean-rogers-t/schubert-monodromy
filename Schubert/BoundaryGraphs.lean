module

public import Schubert.GenericPivotLifts
public import Schubert.ProjectiveMarks
import Mathlib.Tactic.Abel

@[expose] public section

/-! # A difference of two solutions gives linearized constraints

For the difference D of two graph coordinates, the image under D of
each mark of the second graph lies in the corresponding projected tail
of the first. If a change of variables turns this into the same statement
for the first graph's marks, an injective differential forces D to vanish.
-/

namespace Schubert.Boundary
open Matrix Module FrameMap

variable {K α β ι : Type*} [Field K] [Fintype α] {d : ι → ℕ}

abbrev tailSpace (z : Source K α β d) (i : ι) :=
  LinearMap.range (z.2.2.2 i).mulVecLin

/-- Exact secant identity in the normalized graph coordinates. -/
theorem graph_difference {z w : Source K α β d} (h : forget z = forget w) (i : ι) :
    (w.1.1 - z.1.1) *ᵥ w.2.1 i = z.2.2.2 i *ᵥ (z.1.2 i - w.1.2 i) := by
  have e := subtract_columns w i
  rw [← h] at e
  have up : w.2.1 i = w0 z i - z.2.2.1 i *ᵥ w.1.2 i := congrArg Prod.fst e.symm
  have lo : w.1.1 *ᵥ w.2.1 i = z.1.1 *ᵥ w0 z i + z.2.2.2 i *ᵥ z.1.2 i -
      (z.1.1 * z.2.2.1 i + z.2.2.2 i) *ᵥ w.1.2 i := congrArg Prod.snd e.symm
  rw [sub_mulVec,lo,up,mulVec_sub,mulVec_sub,add_mulVec,mulVec_mulVec]
  abel

theorem graph_difference_mem {z w : Source K α β d} (h : forget z = forget w) (i : ι) :
    (w.1.1 - z.1.1).mulVecLin (w.2.1 i) ∈ tailSpace z i :=
  ⟨_,(graph_difference h i).symm⟩

/-- Eliminate a possible graph velocity using the full differential. -/
theorem velocity_zero (z : Source K α β d) (reg : Function.Injective (differential z))
    (D : (α → K) →ₗ[K] β → K) (h : ∀ i, D (z.2.1 i) ∈ tailSpace z i) : D = 0 := by
  classical
  choose l hl using fun i => LinearMap.mem_range.mp (h i)
  let u : Source K α β d := ((D.toMatrix',-l),0)
  have hz : (S z).symm u = 0 := by
    apply reg
    apply (T z).injective
    rw [differential_apply,block_form,map_zero,map_zero]
    refine Prod.ext (funext fun i => ?_) rfl
    change D.toMatrix' *ᵥ z.2.1 i + z.2.2.2 i *ᵥ (-l i) = 0
    rw [LinearMap.toMatrix'_mulVec,mulVec_neg,← hl,mulVecLin_apply,add_neg_cancel]
  have eq : u = 0 := (S z).symm.injective (hz.trans (map_zero _).symm)
  have mat : D.toMatrix' = 0 := congrArg (fun t => t.1.1) eq
  exact LinearMap.toMatrix'.injective (mat.trans (map_zero _).symm)

/-- With k + 1 marks, transport one projective frame to the other. -/
theorem equal_of_few_marks [Fintype ι] {z w : Source K α β d} (h : forget z = forget w)
    (reg : Function.Injective (differential z)) (hv : BasisPosition z.2.1)
    (hw : BasisPosition w.2.1) (n : Fintype.card ι = Fintype.card α + 1) :
    w.1.1 = z.1.1 := by
  obtain ⟨L,hL⟩ := transport n hv hw
  let D := (w.1.1 - z.1.1).mulVecLin
  have vanish : D.comp L.toLinearMap = 0 := by
    apply velocity_zero z reg
    intro i
    obtain ⟨c,hc⟩ := hL i
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hc,map_smul]
    exact (tailSpace z i).smul_mem _ (graph_difference_mem h i)
  apply sub_eq_zero.mp
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨t,rfl⟩ := L.surjective x
  exact LinearMap.congr_fun vanish t

/-- A maximal condition has no tail and contributes the same mark
to both graphs. -/
theorem fixed_mark {z w : Source K α β d} (h : forget z = forget w)
    {i : ι} (hi : d i = 0) :
    z.2.1 i = w.2.1 i ∧ (w.1.1 - z.1.1).mulVecLin (w.2.1 i) = 0 := by
  have emp : IsEmpty (Fin (d i)) := by rw [hi]; infer_instance
  have f (v : Source K α β d) : v.1.2 i = 0 := Subsingleton.elim _ _
  have he := congrArg (fun y => y.2.1 i) h
  change w0 z i = w0 w i at he
  rw [w0,w0,f,f,mulVec_zero,mulVec_zero,add_zero,add_zero] at he
  exact ⟨he,by rw [mulVecLin_apply,graph_difference h,f,f,sub_zero,mulVec_zero]⟩

/-- When at least k − 1 marks are fixed, the difference vanishes on
their span. Every remaining mark together with the fixed marks spans
the whole graph domain, so the remaining constraints transfer as well. -/
theorem equal_of_fixed_marks {z w : Source K α β d} (h : forget z = forget w)
    (reg : Function.Injective (differential z)) (hw : BasisPosition w.2.1)
    (M : Finset ι) (fixed : ∀ i ∈ M, d i = 0) (count : Fintype.card α ≤ M.card + 1) :
    w.1.1 = z.1.1 := by
  classical
  let D := (w.1.1 - z.1.1).mulVecLin
  have vanish : D = 0 := by
    apply velocity_zero z reg
    intro i
    by_cases hi : i ∈ M
    · rw [(fixed_mark h (fixed i hi)).1]
      exact graph_difference_mem h i
    let I := insert i M
    have card : Fintype.card α ≤ Fintype.card I := by
      rw [Fintype.card_coe,show I = insert i M from rfl,Finset.card_insert_of_notMem hi]
      exact count
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
    obtain ⟨b,hb⟩ := hw (e.trans (Function.Embedding.subtype _))
    have mem (j : α) : D (b j) ∈ tailSpace z i := by
      rw [hb]
      change D (w.2.1 (e j).val) ∈ _
      rcases Finset.mem_insert.mp (show (e j).val ∈ insert i M from (e j).property) with eq | mem
      · rw [eq]
        exact graph_difference_mem h i
      · exact (fixed_mark h (fixed _ mem)).2.symm ▸ (tailSpace z i).zero_mem
    rw [← b.sum_repr (z.2.1 i),map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (mem j)
  apply sub_eq_zero.mp
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_zero]
  exact vanish

end Schubert.Boundary
