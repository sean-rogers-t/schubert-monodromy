module

public import ThreeGlobal.ExchangeDerivativeBound
public import ThreeGlobal.ExchangeEliminateGrid

/-!
# A grid of twice the degree bound

There are `d` coefficients per multiplier. The target and every candidate
linear combination have degree at most `2 * d - 1`. The same grid detects
whether any polynomial of degree at most `d` vanishes identically.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {E ι : Type} [Field E] [CharZero E] {d : ℕ}

/-- Detect the zero ideal and a zero inequation on the same grid. -/
theorem zero_on_grid (p : E[X]) (hd : 0 < d) (hp : p.natDegree ≤ d) :
    p = 0 ↔ ∀ r : Fin (2*d), p.eval (r.val : E) = 0 := by
  rw [show 2*d = (2*d-1)+1 from by omega]
  simpa only [eval_zero] using samples p 0 (m := 2*d-1) (hp.trans (by omega)) (by simp)

variable [Fintype ι]

/-- Each derivative membership query becomes a linear system with `2*d`
rows and `d` columns for each equation. -/
theorem derivative_grid (f : ι → E[X]) (g : E[X]) (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : g.natDegree ≤ d) (j : ι) :
    g * derivative (f j) ∈ Ideal.span (Set.range f) ↔
      ∃ x : ι × Fin d → E, ∀ r : Fin (2*d),
        ∑ ij, x ij * ((r.val : E) ^ ij.2.val * (f ij.1).eval (r.val : E)) =
          g.eval (r.val : E) * (derivative (f j)).eval (r.val : E) := by
  obtain _|m := d
  · omega
  rw [derivative_bounded f g hf hg,show 2*(m+1) = m+(m+1)+1 from by omega]
  have dp : (g * derivative (f j)).natDegree ≤ m+(m+1) := by
    have le := (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hf j) 1)
    exact natDegree_mul_le.trans ((Nat.add_le_add hg le).trans (by omega))
  have eq (x : ι × Fin (m+1) → E) :
      (∑ i, expand (m := m) (fun k => x (i,k)) * f i) = g * derivative (f j) ↔
      ∀ r : Fin (m+(m+1)+1),
        ∑ ij, x ij * ((r.val : E) ^ ij.2.val * (f ij.1).eval (r.val : E)) =
          g.eval (r.val : E) * (derivative (f j)).eval (r.val : E) := by
    rw [samples _ _ (natDegree_sum_le_of_forall_le _ _
      (fun i _ => natDegree_mul_le.trans (Nat.add_le_add (deg_expand _) (hf i)))) dp]
    refine forall_congr' fun r => ?_
    simp only [Fintype.sum_prod_type,expand,eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X,Finset.sum_mul,mul_assoc]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨fun ij => (a ij.1).coeff ij.2.val,(eq _).mp ?_⟩
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (· * f i) (expand_coeff (a i) (ha i))).trans e
  rintro ⟨x,hx⟩
  exact ⟨fun i => expand fun k => x (i,k),fun _ => deg_expand _,(eq x).mpr hx⟩

end ThreePlane.Compute.Eliminate
