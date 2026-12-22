module

public import Schubert.GenericPivotRows
public import Schubert.DenseFrameConverse
public import Schubert.MarkedCover

@[expose] public section

/-!
# One fixed moving chart suffices over the independent locus

Begin with a presentation that can depend on the given marked solution.
Changing the rows and columns just permutes the target variables. The
source coordinates in this presentation are therefore independent.
All graph pivots are available, and all normalized coefficients of all
the marked lines are nonzero. Undo both reorderings.
-/

noncomputable section
namespace Schubert.Reindex
open Module Matrix FrameMap FrameInputs ChartInputs Global

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]

@[simp] theorem rearrange_refl {d : ι → ℕ} (y : Target K α β d) :
    rearrange y (Equiv.refl _) (fun _ => Equiv.refl _) = y := rfl

@[simp] theorem rows_refl :
    (Reindex.rows K (Equiv.refl (α ⊕ β))).toLinearMap = LinearMap.id := by
  ext x <;> rfl

variable [Fintype α] [Fintype β] {a : ι → ℕ}

omit [Fintype α] in
theorem independent_graph (z : SFrame K α β a) (hz : AlgebraicIndependent k (entries z)) :
    AlgebraicIndependent k (fun j : β × α => z.1.1 j.1 j.2) :=
  hz.comp (fun j => .inr (.inl j)) (Sum.inr_injective.comp Sum.inl_injective)

/-- The original first coefficient is nonzero, regardless of which
coefficient was normalized in the reordered chart. -/
theorem original_mark
    {y : Target K α β (fun i => Fintype.card β - a i)}
    {M : Family y} {p : Equiv.Perm (α ⊕ β)}
    {q : Cols (fun i => Fintype.card β - a i)} {z : SFrame K α β a}
    (h : Presents y M p q z) (hz : AlgebraicIndependent k (entries z)) (i : ι) :
    ∃ l : Fin (Fintype.card β - a i) → K,
      (M.snd i).val = Submodule.span K {frame y i (1,-l)} := by
  let u : Option (Fin (Fintype.card β - a i)) → K :=
    fun j => ((q i).symm j).elim 1 (-z.1.2 i)
  have hn : u none ≠ 0 := by
    unfold u
    cases (q i).symm none with
    | none => exact one_ne_zero
    | some j => exact neg_ne_zero.mpr (hz.ne_zero (.inr (.inr (.inl ⟨i,j⟩))))
  let v := fun j => u (some j)
  have mark : (M.snd i).val = Submodule.span K {frame y i (u none,v)} := by
    apply Submodule.map_injective_of_injective (Reindex.rows K p).injective
    rw [h.2.2, Submodule.map_span,Set.image_singleton]
    have combo := rearrange_combo y p q i u
    have eq : (u (q i none),fun j => u (q i (some j))) = (1,-z.1.2 i) := by
      simp [u]
      rfl
    rw [eq] at combo
    rw [combo]
    rfl
  refine ⟨-((u none)⁻¹ • v),?_⟩
  have scale : ((1 : K),(u none)⁻¹ • v) = (u none)⁻¹ • (u none,v) :=
    Prod.ext (inv_mul_cancel₀ hn).symm rfl
  rw [neg_neg, scale, map_smul, Submodule.span_singleton_smul_eq (inv_ne_zero hn).isUnit, mark]

/-- Transfer a given generic presentation to the prescribed first rows
and first columns. -/
theorem original_presentation
    {y : Target K α β (fun i => Fintype.card β - a i)}
    {M : Family y} {p : Equiv.Perm (α ⊕ β)}
    {q : Cols (fun i => Fintype.card β - a i)} {z : SFrame K α β a}
    (h : Presents y M p q z) (hz : AlgebraicIndependent k (entries z)) :
    ∃ w : SFrame K α β a, Presents y M (Equiv.refl _) (fun _ => Equiv.refl _) w := by
  have piv := leading_original M.fst.val M.fst.property.1 p z.1.1 h.2.1
    (independent_graph z hz)
  obtain ⟨A,hA⟩ := graph_of_pivot M.fst.val (Equiv.refl _) piv
  choose l hl using original_mark h hz
  have inc : Incident A l y := by
    intro i
    have mem : frame y i (1,-l i) ∈ (M.snd i).val := by
      rw [hl i]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hm : frame y i (1,-l i) ∈ M.fst.val := ((M.snd i).property.2 mem).1
    have eq := hA
    rw [rows_refl,Submodule.map_id] at eq
    rw [eq] at hm
    obtain ⟨t,ht⟩ := hm
    change (frame y i (1,-l i)).2 = A *ᵥ (frame y i (1,-l i)).1
    rw [← ht]
    rfl
  let P : Incidence K α β (fun i => Fintype.card β - a i) := ⟨((A,l),y),inc⟩
  refine ⟨incidenceEquiv.symm P,forget_incidenceEquiv_symm P,hA,fun i => ?_⟩
  rw [rows_refl,Submodule.map_id]
  exact hl i

variable [Fintype ι]

/-- A single fixed graph chart and the first-column marking chart
simultaneously present every marked solution of an independent target. -/
theorem generic_presents (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) (M : Family y) :
    ∃ z : SFrame K α β a, Presents y M (Equiv.refl _) (fun _ => Equiv.refl _) z := by
  obtain ⟨p,q,z,h⟩ := presents y M
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  apply original_presentation (k:=k) h
  apply independent_entries e z
  rw [values,h.1,permute_target]
  exact hy.comp _ (Equiv.injective _)

end Schubert.Reindex
