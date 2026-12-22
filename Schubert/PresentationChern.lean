module

public import Schubert.AlternantFactors
public import Schubert.PresentationBasic

@[expose] public section

/-!
# The Chern relation

Taking every variable in the deletion argument gives the positive-degree
coefficients of the product of the two total Chern series. Expand the
first series by subsets to identify the elementary coefficients.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k r : ℕ}

theorem signed_subset (s : Finset (Fin k)) :
    (∏ i ∈ s, -(Polynomial.X * Polynomial.C (X i : MvPolynomial (Fin k) ℤ))) =
      Polynomial.C ((-1)^s.card * ∏ i ∈ s, X i) * Polynomial.X ^ s.card := by
  refine (Finset.prod_neg (s:=s) (fun i => Polynomial.X *
    Polynomial.C (X i : MvPolynomial (Fin k) ℤ))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,← map_prod,
    map_mul,map_pow,map_neg,map_one]
  ac_rfl

theorem signed_elementary (k n : ℕ) :
    (Delete.factors (univ : Finset (Fin k))).coeff n =
      (-1)^n * esymm (Fin k) ℤ n := by
  unfold Delete.factors
  simp only [sub_eq_add_neg]
  rw [prod_one_add,Polynomial.finsetSum_coeff,esymm,powersetCard_eq_filter,mul_sum,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [signed_subset,Polynomial.coeff_C_mul_X_pow]
  by_cases eq : n = s.card
  · rw [eq,ite_eq_left rfl]
  · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq)]

theorem no_variables (hr : 0 < r) : Delete.rest (univ : Finset (Fin k)) r = 0 := by
  unfold Delete.rest
  apply sum_eq_zero
  intro s hs
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨i,hi⟩ := Sym.exists_mem s
    exact (Delete.mem.mp hs i (mem_univ _) hi).elim

theorem chern_polynomial (k : ℕ) (hr : 0 < r) :
    ∑ i ∈ range (k+1), (-1)^i * esymm (Fin k) ℤ i * h k r i = 0 := by
  have eq := Delete.convolution (univ : Finset (Fin k)) r 0
  simpa only [card_univ,Fintype.card_fin,zero_add,signed_elementary,Delete.shifted,
    Nat.zero_le,ite_true,Nat.sub_zero,no_variables hr] using eq

/-- Elementary symmetric functions in the dual tautological roots. -/
def E (k n : ℕ) : Sym k := ⟨esymm _ _ n, esymm_isSymmetric _ _ _⟩

theorem chern (k : ℕ) (hr : 0 < r) :
    ∑ i ∈ range (k+1), (-1)^i * E k i * entries k r i = 0 := by
  apply Subtype.ext
  let ev := (symmetricSubalgebra (Fin k) ℤ).val
  change ev _ = ev 0
  rw [map_sum,map_zero,← chern_polynomial k hr]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,map_pow,map_neg,map_one]
  have he : ev (entries k r i) = h k r i := by
    unfold entries h
    split
    · rfl
    · exact map_zero ev
  rw [he]
  rfl

end Schubert.Presentation
