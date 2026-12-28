module

public import ThreeGlobal.ExchangeTerms
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bounded linear projections of a finite set of tuples

Write each tuple as the coefficients of a polynomial in the fixed
coordinate order. A pair of distinct tuples can collide at no more
than the degree of their difference. We count each unordered pair once.
-/

@[expose] public section
namespace ThreePlane.Compute.Separate

open Encodable Polynomial

variable {T σ E : Type}

/-- Include one more integer than the maximum number of forbidden values. -/
def trials (σ : Type) [Fintype σ] (bound : ℕ) : List ℕ :=
  List.range (bound.choose 2 * (Fintype.card σ - 1) + 1)

section Coordinates

variable [Fintype σ] [Encodable σ] [DecidableEq σ]

/-- Linear form with successive powers of the trial integer as coefficients. -/
def linear (t : ℕ) : Term T σ :=
  let l := sortedUniv σ
  (l.map fun i => Term.var i * Term.lit ((t : ℤ) ^ l.idxOf i)).sum

variable [Field E]

omit [Fintype σ] [Encodable σ] [DecidableEq σ] in
private theorem eval_sum (x : T → E) (y : σ → E) (l : List (Term T σ)) :
    Term.eval x y l.sum = (l.map (Term.eval x y)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem eval_linear (x : T → E) (y : σ → E) (t : ℕ) :
    Term.eval x y (linear t) = ∑ i, y i * (t : E) ^ (sortedUniv σ).idxOf i := by
  have lit (n : ℕ) : Term.eval x y (.lit ((t : ℤ)^n)) = (t : E)^n := by
    rw [Term.eval,Int.cast_pow,Int.cast_natCast]
  rw [linear,eval_sum,List.map_map,← List.sum_toFinset _ (sortedUniv_nodup σ),
    sortedUniv_toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun a => y i * a) (lit ((sortedUniv σ).idxOf i))

private noncomputable def poly (y : σ → E) : E[X] :=
  ∑ i, C (y i) * X ^ (sortedUniv σ).idxOf i

private theorem poly_coeff (y : σ → E) (i : σ) :
    (poly y).coeff ((sortedUniv σ).idxOf i) = y i := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow,List.idxOf_inj (mem_sortedUniv i)]
  simp

private theorem poly_degree (y : σ → E) :
    (poly y).natDegree ≤ Fintype.card σ - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  have h := List.idxOf_lt_length_of_mem (mem_sortedUniv i)
  rw [length_sortedUniv] at h
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

end Coordinates

private theorem avoid_roots [Field E] [CharZero E] {n m bound : ℕ} (p : Fin n → E[X])
    (inj : Function.Injective p) (deg : ∀ i, (p i).natDegree ≤ m) (le : n ≤ bound) :
    ∃ t < bound.choose 2 * m + 1, Function.Injective (fun i => (p i).eval (t : E)) := by
  classical
  let s := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2
  let bad (q : Fin n × Fin n) := (p q.1 - p q.2).roots.toFinset
  have size : s.card = n.choose 2 := by
    rw [show s.card = _ from Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]
  have count : (s.biUnion bad).card ≤ bound.choose 2 * m := calc
    _ ≤ ∑ q ∈ s, (bad q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ s, m := by
      refine Finset.sum_le_sum fun q _ => ?_
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_sub_le _ _).trans (max_le (deg q.1) (deg q.2))))
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul,size]
      exact Nat.mul_le_mul_right m (Nat.choose_le_choose 2 le)
  obtain ⟨t,ht,free⟩ : ∃ t < bound.choose 2 * m + 1, (t : E) ∉ s.biUnion bad := by
    by_contra! h
    let f : Fin (bound.choose 2 * m + 1) → ↥(s.biUnion bad) := fun i => ⟨_,h i i.isLt⟩
    have hi : Function.Injective f := by
      intro i j eq
      have e : (i.val : E) = j.val := congrArg Subtype.val eq
      exact Fin.ext (Nat.cast_injective e)
    have := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin,Fintype.card_coe] at this
    omega
  have sep (i j : Fin n) (lt : i < j) : (p i).eval (t : E) ≠ (p j).eval (t : E) := by
    intro eq
    have nz := sub_ne_zero.mpr (inj.ne lt.ne)
    apply free
    refine Finset.mem_biUnion.mpr ⟨(i,j),by simp [s,lt],?_⟩
    change (t : E) ∈ (p i - p j).roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def,eval_sub,eq,sub_self]
  refine ⟨t,ht,fun i j eq => ?_⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j h eq).elim
  · exact h
  exact (sep j i h eq.symm).elim

theorem exists_injective [Fintype σ] [Encodable σ] [DecidableEq σ] [Field E] [CharZero E]
    (x : T → E) (S : Set (σ → E)) (fin : S.Finite) (bound : ℕ) (le : Nat.card ↥S ≤ bound) :
    ∃ t ∈ trials σ bound, S.InjOn (fun y => Term.eval x y (linear t)) := by
  let := fin.fintype
  let e := (Fintype.equivFin ↥S).symm
  let p := fun i => poly (e i).val
  have inj : Function.Injective p := by
    intro i j eq
    apply e.injective
    apply Subtype.ext
    funext k
    rw [← poly_coeff (e i).val k,← poly_coeff (e j).val k]
    exact congrArg (fun q : E[X] => q.coeff ((sortedUniv σ).idxOf k)) eq
  rw [Nat.card_eq_fintype_card] at le
  obtain ⟨t,ht,sep⟩ := avoid_roots p inj (fun i => poly_degree (e i).val) le
  refine ⟨t,List.mem_range.mpr ht,?_⟩
  intro y hy z hz eq
  have same : e.symm ⟨y,hy⟩ = e.symm ⟨z,hz⟩ := by
    apply sep
    simpa only [p,e.apply_symm_apply,poly,eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X,eval_linear] using eq
  exact congrArg Subtype.val (e.symm.injective same)

end ThreePlane.Compute.Separate
