module

public import Schubert.SourceFamilyLift

@[expose] public section

/-! # Every marked point has a presentation

Choose a basis of the solution and a nonzero generator of each marked
line. Inside each input space independently, complete the generator to a
basis. This includes points where the intersection is larger than the
chosen line.
-/

noncomputable section
namespace Schubert.Parametric
open Module Descent Reindex Global

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}

section Basis
variable {V J : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype J]

theorem spanning_columns (B : Submodule K V) (hdim : finrank K B = Fintype.card J) :
    ∃ v : J → V, B = Submodule.span K (Set.range v) := by
  let b := (finBasisOfFinrankEq K B hdim).reindex (Fintype.equivFin J).symm
  refine ⟨B.subtype ∘ b,?_⟩
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem complete_mark (B : Submodule K V) (hdim : finrank K B = 1 + Fintype.card J)
    (x : V) (hx : x ∈ B) (hne : x ≠ 0) :
    ∃ v : J → V, B =
      Submodule.span K (Set.range (Sum.elim (fun _ : Unit => x) v)) := by
  let w : B := ⟨x,hx⟩
  have nw : w ≠ 0 := fun e => hne (congrArg Subtype.val e)
  obtain ⟨C,hC⟩ := (Submodule.span K {w}).exists_isCompl
  have hc := Submodule.finrank_add_eq_of_isCompl hC
  rw [hdim,finrank_span_singleton nw] at hc
  obtain ⟨t,ht⟩ := spanning_columns C (Nat.add_left_cancel hc)
  refine ⟨B.subtype ∘ t,?_⟩
  have h := congrArg (Submodule.map B.subtype) hC.sup_eq_top
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, ht,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
  rw [Set.Sum.elim_range,Set.range_const,Set.range_comp,Submodule.span_union]
  exact h.symm
end Basis

/-- Realize arbitrary solution columns, mark coordinates and extra
input columns simultaneously by a tuple of scalar parameters. -/
theorem pack {R : Type*} [CommRing R] (a : ι → ℕ) (v : α → Space R α β) (w : ι → α → R)
    (t : ∀ i, Fin (Fintype.card β - a i) → Space R α β) :
    ∃ x : Idx α β a → R, solutionColumns x = v ∧
      (∀ i, mark x i = columns v (w i)) ∧
      ∀ i, inputColumns x i = Sum.elim (fun _ : Unit => mark x i) (t i) := by
  let x : Idx α β a → R
    | .inl (r,j) => coord (v j) r
    | .inr (.inl (i,j)) => w i j
    | .inr (.inr ⟨i,r,j⟩) => coord (t i j) r
  refine ⟨x,rfl,fun _ => rfl,?_⟩
  intro i
  funext j
  cases j <;> rfl

theorem exists_presentation (hk : 0 < Fintype.card α)
    (T : Total K α β (Model.inputRanks α β a)) :
    ∃ x : Idx α β a → K, Presents x T := by
  obtain ⟨v,hv⟩ := spanning_columns T.2.1.toSubmodule (solution_dim T.2.1)
  have dim (i : ι) := line_dim (by omega : 0 < Fintype.card α + Fintype.card β) (T.2.2 i).val
  choose l ln using fun i => finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (T.2.2 i).val.toSubmodule by rw [dim]; exact Nat.zero_lt_one)
  have nz (i : ι) : (l i).val ≠ 0 := fun e => ln i (Subtype.ext e)
  have mem (i : ι) := (T.2.2 i).property (l i).property
  have gen (i : ι) : (l i).val ∈ LinearMap.range (columns v) := by
    rw [columns_span,← hv]
    exact (mem i).1
  choose w hw using fun i => (LinearMap.mem_range.mp (gen i))
  choose t ht using fun i => complete_mark (J := Fin (Fintype.card β - a i))
    (T.1 i).toSubmodule (by rw [input_dim hk,Fintype.card_fin]) (l i).val (mem i).2 (nz i)
  obtain ⟨x,hx,hm,hi⟩ := pack a v w t
  refine ⟨x,?_,?_,?_⟩
  · rw [hx,hv]
  · intro i
    rw [show lineColumns x i = fun _ : Unit => mark x i from rfl,
      Set.range_const,hm,hw]
    exact eq_span_singleton_of_mem_of_finrank_eq_one (dim i) (l i).property (nz i)
  · intro i
    rw [hi,hm,hw]
    exact ht i

end Schubert.Parametric
