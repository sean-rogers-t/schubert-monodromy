module

public import ThreeGlobal.ExchangeDerivativeRoots
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Linear degree bound for the derivative test

For the target `g * derivative (f j)`, reduce the multipliers modulo the
very same equation `f j`. If its actual degree is positive, the degree of
each residue is strictly smaller. The target and residual sum therefore
have degree at most `d + natDegree (f j) - 1`. Dividing their difference
by `f j` leaves a correction of degree at most `d - 1`.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {E ι : Type} [Field E] [Fintype ι] {d : ℕ}

/-- Membership of each derivative target needs only multipliers of degree
at most `d - 1`. This also covers constant equations and equations which
vanish identically after specialization. -/
theorem derivative_bounded (f : ι → E[X]) (g : E[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) (j : ι) :
    g * derivative (f j) ∈ Ideal.span (Set.range f) ↔
      ∃ a : ι → E[X], (∀ i, (a i).natDegree ≤ d - 1) ∧
        ∑ i, a i * f i = g * derivative (f j) := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  refine ⟨?_,fun ⟨a,_,h⟩ => ⟨a,h⟩⟩
  rintro ⟨u,hu⟩
  by_cases hc : (f j).natDegree = 0
  · have hz : derivative (f j) = 0 := by
      rw [eq_C_of_natDegree_eq_zero hc,derivative_C]
    exact ⟨fun _ => 0,by simp,by simp [hz]⟩
  have hj : f j ≠ 0 := by
    intro h
    simp [h] at hc
  let r (i : ι) := u i % f j
  let v := ∑ i, u i / f j * f i
  let R := ∑ i, r i * f i
  have rd (i : ι) : (r i).natDegree ≤ (f j).natDegree - 1 := by
    by_cases hz : r i = 0
    · simp [hz]
    exact Nat.le_sub_one_of_lt (natDegree_lt_natDegree hz (degree_mod_lt _ hj))
  have eq : R + f j * v = g * derivative (f j) := by
    unfold R v
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← add_mul,show r i + f j * (u i / f j) = u i from
      EuclideanDomain.mod_add_div _ _]
  have vd : v.natDegree ≤ d - 1 := by
    by_cases hv : v = 0
    · simp [hv]
    have degR : R.natDegree ≤ (f j).natDegree - 1 + d :=
      natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_mul_le.trans (Nat.add_le_add (rd i) (hf i))
    have degP : (g * derivative (f j)).natDegree ≤ d + ((f j).natDegree - 1) :=
      natDegree_mul_le.trans (Nat.add_le_add hg (natDegree_derivative_le _))
    have le := natDegree_sub_le (g * derivative (f j)) R
    rw [← eq_sub_iff_add_eq'.mpr eq,natDegree_mul hj hv] at le
    omega
  refine ⟨fun i => r i + if i = j then v else 0,?_,?_⟩
  · intro i
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (rd i).trans (Nat.sub_le_sub_right (hf j) 1)
    split
    · exact vd
    simp
  · simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [mul_comm v]
    exact eq

end ThreePlane.Compute.Eliminate
