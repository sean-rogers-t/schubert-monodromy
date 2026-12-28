module

public import ThreeGlobal.ExchangeEliminateRoots
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Effective bounds on the univariate ideal-membership calculation

Reduce each coefficient modulo any one nonzero equation. All residue
terms have bounded degree. The remaining multiple of the chosen equation
then has a degree bound independent of the original ideal witness.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {E ι : Type} [Field E] [Fintype ι] {d : ℕ}

private theorem residual (p q : E[X]) (hq : q ≠ 0) :
    (p % q).natDegree ≤ q.natDegree := by
  by_cases h : p % q = 0
  · simp [h]
  exact (natDegree_lt_natDegree h (degree_mod_lt p hq)).le

theorem bounded (f : ι → E[X]) (p : E[X]) (hf : ∀ i, (f i).natDegree ≤ d) :
    p ∈ Ideal.span (Set.range f) ↔
      ∃ a : ι → E[X], (∀ i, (a i).natDegree ≤ max p.natDegree (d + d)) ∧
        ∑ i, a i * f i = p := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  refine ⟨?_,fun ⟨a,_,h⟩ => ⟨a,h⟩⟩
  rintro ⟨u,hu⟩
  by_cases all : ∀ i, f i = 0
  · exact ⟨fun _ => 0,by simp,by simpa [all] using hu⟩
  obtain ⟨j,hj⟩ := not_forall.mp all
  let r (i : ι) := u i % f j
  let v := ∑ i, u i / f j * f i
  let R := ∑ i, r i * f i
  have rd (i : ι) : (r i).natDegree ≤ d := (residual _ _ hj).trans (hf j)
  have Rd : R.natDegree ≤ d+d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_mul_le.trans (Nat.add_le_add (rd i) (hf i)))

  have eq : R + f j * v = p := by
    unfold R v
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← add_mul,show r i + f j * (u i / f j) = u i from
      EuclideanDomain.mod_add_div _ _]
  have vd : v.natDegree ≤ max p.natDegree (d+d) := by
    by_cases hv : v = 0
    · simp [hv]
    have e := (eq_sub_iff_add_eq'.mpr eq : f j * v = p - R)
    calc
      _ ≤ (f j * v).natDegree := natDegree_le_of_dvd (dvd_mul_left _ _) (mul_ne_zero hj hv)
      _ = (p - R).natDegree := congrArg natDegree e
      _ ≤ _ := (natDegree_sub_le _ _).trans (max_le_max le_rfl Rd)
  refine ⟨fun i => r i + if i = j then v else 0,?_,?_⟩
  · intro i
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact le_trans (rd i) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
    split
    · exact vd
    simp
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [mul_comm v]
    exact eq

/-- Uniform cap even when the degree of g drops upon specialization. -/
def cap (d : ℕ) := max (d*d) (d+d)

theorem eliminate_bound [Infinite E] [IsAlgClosed E]
    (f : ι → E[X]) (g : E[X]) (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (¬ ∃ z, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0) ↔
      ∃ a : ι → E[X], (∀ i, (a i).natDegree ≤ cap d) ∧ ∑ i, a i * f i = g^d := by
  rw [no_point_iff f g hd hf]
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := (bounded f _ hf).mp h
    refine ⟨a,fun i => (ha i).trans (max_le_max ?_ le_rfl),e⟩
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left d hg
  exact fun ⟨a,_,h⟩ => Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,h⟩

end ThreePlane.Compute.Eliminate
