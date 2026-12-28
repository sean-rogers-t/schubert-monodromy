module

public import ThreeGlobal.ExchangeDerivativeGrid
public import ThreeGlobal.ExchangeEliminateLinear

/-!
# One shared matrix for the derivative targets

A nonzero equation contributes `d` independent columns. Only ranks from
`d` through `2*d - 1` can witness a strict increase on adjoining a target.
If all equations vanish, use the separate test on the inequation.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial Module

variable {E ι : Type} [Field E] {d : ℕ}

/-- The column indexed by `(i,k)` samples `X^k * f i` on the grid. -/
noncomputable def derivativeMatrix (d : ℕ) (f : ι → E[X]) :
    Matrix (Fin (2*d)) (ι × Fin d) E :=
  Matrix.of fun r ik => (r.val : E) ^ ik.2.val * (f ik.1).eval (r.val : E)

noncomputable def derivativeColumn (d : ℕ) (g p : E[X]) (r : Fin (2*d)) : E :=
  g.eval (r.val : E) * (derivative p).eval (r.val : E)

variable [Fintype ι] [CharZero E]

theorem derivative_mem_iff_rank (f : ι → E[X]) (g : E[X]) (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) (j : ι) :
    g * derivative (f j) ∈ Ideal.span (Set.range f) ↔
      (augmented (derivativeMatrix d f) (derivativeColumn d g (f j))).rank ≤
        (derivativeMatrix d f).rank :=
  (derivative_grid f g hd hf hg j).trans (solvable_iff _ _)

/-- A vanishing linear combination of these columns would give a
polynomial of degree less than `2*d` with `2*d` distinct roots. -/
theorem derivative_rank_ge (f : ι → E[X]) (j : ι) (hj : f j ≠ 0)
    (hd : 0 < d) (hf : (f j).natDegree ≤ d) : d ≤ (derivativeMatrix d f).rank := by
  obtain _|m := d
  · omega
  let A := (derivativeMatrix (m+1) f).submatrix id (fun i : Fin (m+1) => (j,i))
  have li : LinearIndependent E A.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have e : expand x * f j = 0 := by
      apply (samples _ _ (natDegree_mul_le.trans (Nat.add_le_add (deg_expand _) hf))
        (by simp)).mpr
      intro r
      let t : Fin (2*(m+1)) := ⟨r.val,by omega⟩
      have he := congrFun hx t
      simpa only [A,Matrix.col_apply,Matrix.submatrix_apply,derivativeMatrix,Matrix.of_apply,
        id_eq,t,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,expand,eval_mul,
        eval_finsetSum,eval_C,eval_pow,eval_X,eval_zero,Finset.sum_mul,mul_assoc] using he
    have z := (mul_eq_zero.mp e).resolve_right hj
    have c := congrArg (fun p : E[X] => p.coeff i.val) z
    simpa [expand,finsetSum_coeff,coeff_C_mul_X_pow,← Fin.ext_iff] using c
  have eq : A.rank = m+1 := by
    rw [← Matrix.finrank_span_range_col,finrank_span_eq_card li,Fintype.card_fin]
  exact eq.symm.trans_le (Matrix.rank_submatrix_le _ _ _)

variable [IsAlgClosed E]

/-- A solution exists exactly in the all-zero case with a nonzero guard
or when at least one of the derivative columns increases the rank. -/
theorem derivative_rank_iff (f : ι → E[X]) (g : E[X]) (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (∃ z, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0) ↔
      ((∀ i, f i = 0) ∧ g ≠ 0) ∨ ∃ j,
        (derivativeMatrix d f).rank <
          (augmented (derivativeMatrix d f) (derivativeColumn d g (f j))).rank := by
  apply not_iff_not.mp
  rw [derivative_no_point_iff]
  simp only [derivative_mem_iff_rank f g hd hf hg,not_or,not_and,ne_eq,not_not,not_exists,not_lt]

/-- Test the upper rank bound only once for each candidate rank. -/
theorem derivative_cut_iff (f : ι → E[X]) (g : E[X]) (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (∃ z, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0) ↔
      ((∀ i, f i = 0) ∧ g ≠ 0) ∨ ∃ r ∈ List.range' d d,
        (derivativeMatrix d f).rank ≤ r ∧ ∃ j, r+1 ≤
          (augmented (derivativeMatrix d f) (derivativeColumn d g (f j))).rank := by
  rw [derivative_rank_iff f g hd hf hg]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj⟩
    have ne : f j ≠ 0 := by
      intro e
      exact hj.not_ge ((derivative_mem_iff_rank f g hd hf hg j).mp (by simp [e]))
    refine ⟨_,List.mem_range'_1.mpr ⟨derivative_rank_ge f j ne hd (hf j),?_⟩,
      le_rfl,j,hj⟩
    exact (lt_of_lt_of_le hj (Matrix.rank_le_card_height _)).trans_eq
      ((Fintype.card_fin _).trans (Nat.two_mul d))
  rintro ⟨r,_,hr,j,hj⟩
  exact ⟨j,lt_of_le_of_lt hr hj⟩

end ThreePlane.Compute.Eliminate
