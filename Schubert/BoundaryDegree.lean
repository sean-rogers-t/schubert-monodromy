module

public import Schubert.BoundaryGraphs
public import Schubert.SheetsDegree

@[expose] public section

/-! # Degree one in the two boundary regimes

With k + 1 marks, projective equivalence changes any difference of
solutions into an infinitesimal motion. With at least k − 1 maximal
conditions, the same conclusion holds without changing coordinates.
For independent inputs the differential has zero kernel and the
single chart captures every solution, forcing uniqueness. In
characteristic zero the established sheet count gives field degree one.
-/

namespace Schubert.Boundary
open FrameMap Intrinsic Finset

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- A numerical alternative, stated without any positivity restriction
on the individual condition sizes. -/
def Small (k m : ℕ) (a : ι → ℕ) : Prop :=
  Fintype.card ι ≤ k + 1 ∨ k ≤ (univ.filter fun i => a i = m).card + 1

theorem Small.cases {k m : ℕ} (h : Small k m a) (hm : 0 < m) (cap : ∀ i, a i ≤ m)
    (total : ∑ i, a i = k * m) :
    Fintype.card ι = k + 1 ∨ k ≤ (univ.filter fun i => a i = m).card + 1 := by
  rcases h with count | fixed
  · by_cases all : ∀ i, a i = m
    · have eq : Fintype.card ι = k := Nat.eq_of_mul_eq_mul_right hm
        (by rw [← total, sum_const_nat (fun i _ => all i),card_univ])
      right
      simp [all,eq]
    push Not at all
    obtain ⟨i,hi⟩ := all
    have lt : (∑ i, a i) < ∑ _i : ι, m :=
      sum_lt_sum (fun i _ => cap i) ⟨i,mem_univ _,lt_of_le_of_ne (cap i) hi⟩
    rw [total,sum_const_nat (fun _ _ => rfl),card_univ] at lt
    have := Nat.lt_of_mul_lt_mul_right lt
    exact Or.inl (by omega)
  · exact Or.inr fixed

theorem same_graph (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (small : Small (Fintype.card α) (Fintype.card β) a)
    {z w : SFrame K α β a} (eq : forget z = forget w)
    (hy : AlgebraicIndependent k (values z)) : w.1.1 = z.1.1 := by
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have reg := (generic_differential hk hm cap total z hy).injective
  have hy' : AlgebraicIndependent k (values w) := by rwa [values,← eq]
  have hw := basis_marks hk w (independent_entries e w hy')
  rcases small.cases hm cap total with few | fixed
  · exact equal_of_few_marks eq reg (basis_marks hk z (independent_entries e z hy)) hw few
  · exact equal_of_fixed_marks eq reg hw _ (fun i hi =>
      Nat.sub_eq_zero_of_le ((mem_filter.mp hi).2.ge)) fixed

/-- Over an arbitrary field, independent inputs have at most one
solution in either boundary regime, in every characteristic. -/
theorem unique_solution (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (small : Small (Fintype.card α) (Fintype.card β) a)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a := a) y)) :
    Subsingleton (Solutions (Fintype.card α) (planes y)) := by
  let E := generic_framed_equiv hk hm cap total y hy
  refine ⟨fun H J => ?_⟩
  obtain ⟨⟨z,hz⟩,rfl⟩ := E.surjective H
  obtain ⟨⟨w,hw⟩,rfl⟩ := E.surjective J
  have he : w.1.1 = z.1.1 := same_graph hk hm cap total small (hz.trans hw.symm)
    (by rw [values,hz]; exact hy)
  apply Subtype.ext
  change graph z = graph w
  rw [graph,graph,he]

end Schubert.Boundary

namespace Schubert.Sheets.Cover
open FrameMap

variable {k F S α β ι : Type*} [Field k] [Field F] [Field S]
    [Algebra k F] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

/-- In either boundary regime the generic field extension has degree one. -/
theorem degree_one [CharZero k] (C : Cover k y z)
    (small : Boundary.Small (Fintype.card α) (Fintype.card β) a) :
    Module.finrank F S = 1 := by
  rw [← C.card (AlgebraicClosure F),Nat.card_eq_one_iff_unique]
  exact ⟨Boundary.unique_solution C.hk C.hm C.cap C.total small _
    (independent_mapTarget (AlgebraicClosure F) y C.independent),C.embedding.map C.sheets⟩

end Schubert.Sheets.Cover
