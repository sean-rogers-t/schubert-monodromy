module

public import ThreeGlobal.ExchangeEliminateBound
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! Turn the bounded identity into finitely many scalar linear equations.
The interpolation grid is used only for the last polynomial variable.
All other variables and flag coordinates remain formal. -/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {E ι : Type} [Field E] {m d : ℕ}

theorem samples [CharZero E] (p q : E[X]) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    p = q ↔ ∀ i : Fin (m+1), p.eval (i.val : E) = q.eval (i.val : E) := by
  classical
  refine ⟨fun e i => by rw [e],fun h => ?_⟩
  by_contra hn
  let r := p-q
  have nz := sub_ne_zero.mpr hn
  have mem (i : Fin (m+1)) : (i.val : E) ∈ r.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def,eval_sub,h,sub_self]
  let f : Fin (m+1) → ↥(r.roots.toFinset) := fun i => ⟨_,mem i⟩
  have inj : Function.Injective f := by
    intro a b he
    have s : (a.val : E) = b.val := congrArg Subtype.val he
    exact Fin.ext (Nat.cast_injective s)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at le
  have t := le.trans (Multiset.toFinset_card_le _)
  exact Nat.not_succ_le_self m (t.trans ((card_roots' r).trans
      ((natDegree_sub_le p q).trans (max_le hp hq))))

noncomputable def expand (x : Fin (m+1) → E) : E[X] := ∑ j, C (x j) * X ^ j.val

theorem expand_coeff (p : E[X]) (h : p.natDegree ≤ m) :
    expand (m := m) (fun j => p.coeff j.val) = p := by
  unfold expand
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le h)).symm

theorem deg_expand (x : Fin (m+1) → E) : (expand x).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

variable [Fintype ι]

theorem finite_equations [CharZero E]
    (f : ι → E[X]) (p : E[X]) (hf : ∀ i, (f i).natDegree ≤ d) (hp : p.natDegree ≤ m) :
    (∃ a : ι → E[X], (∀ i, (a i).natDegree ≤ m) ∧ ∑ i, a i * f i = p) ↔
    ∃ x : ι × Fin (m+1) → E, ∀ r : Fin (m+d+1),
      ∑ ij, x ij * ((r.val : E) ^ ij.2.val * (f ij.1).eval (r.val : E)) = p.eval (r.val : E) := by
  have h (x : ι × Fin (m+1) → E) :
      (∑ i, expand (m := m) (fun j => x (i,j)) * f i) = p ↔
      ∀ r : Fin (m+d+1),
        ∑ ij, x ij * ((r.val : E) ^ ij.2.val * (f ij.1).eval (r.val : E)) = p.eval (r.val : E) := by
    rw [samples _ _ (m := m+d) (natDegree_sum_le_of_forall_le _ _
      (fun i _ => natDegree_mul_le.trans (Nat.add_le_add (deg_expand _) (hf i))))
        (hp.trans (Nat.le_add_right _ _))]
    refine forall_congr' fun r => ?_
    simp only [Fintype.sum_prod_type,expand,eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X,Finset.sum_mul,mul_assoc]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨fun ij => (a ij.1).coeff ij.2.val,(h _).mp ?_⟩
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (· * f i) (expand_coeff (a i) (ha i))).trans e
  rintro ⟨x,hx⟩
  exact ⟨fun i => expand fun j => x (i,j),fun _ => deg_expand _,(h x).mpr hx⟩

end ThreePlane.Compute.Eliminate
