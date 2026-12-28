module

public import ThreeGlobal.ExchangeSimplifyCommonFlags

/-!
# A line forced by rows at several independent labels

For one chosen row per partition, count the rows strictly below it.
If those counts sum to k in a problem of height k+1, every solution has
a nonzero vector in all the marked steps. If the chosen lengths also sum
to m, these steps have total codimension n in dimension n+1. Their common
line is then forced. Removing the chosen rows gives the new rectangle.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame ThreePlane.Compute Module Submodule

variable {L ι : Type} [Field L] [Fintype ι] {n k m : ℕ}
  {a : ι → Fin (k+1) → ℕ} {r : ι → Fin (k+1)}

def Balanced (a : ι → Fin (k+1) → ℕ) (m : ℕ) (r : ι → Fin (k+1)) : Prop :=
  (∑ i, (k - (r i).val)) = k ∧ (∑ i, a i (r i)) = m

def erase (a : ι → Fin (k+1) → ℕ) (r : ι → Fin (k+1)) (i : ι) (j : Fin k) : ℕ :=
  a i ((r i).succAbove j)

def marks (s : Shape a (n+1) m) (r : ι → Fin (k+1)) (i : ι) : Fin (n+1) :=
  ⟨m + (r i).val - a i (r i),by have := s.size; omega⟩

theorem Balanced.total (hr : Balanced a m r) (s : Shape a (n+1) m) : Total (marks s r) := by
  have size := s.size
  have term (i) : n - (marks s r i).val = (k - (r i).val) + a i (r i) := by
    have := s.bound i (r i)
    dsimp only [marks]
    omega
  rw [Total,Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib,hr.1,hr.2]
  omega

theorem Balanced.shape (hr : Balanced a m r) (s : Shape a (n+1) m) : Shape (erase a r) n m := by
  refine ⟨by have := s.size; omega,fun i => (s.rows i).comp_monotone
    (Fin.strictMono_succAbove (r i)).monotone,fun i _ => s.bound i _,?_⟩
  have term (i) : ∑ j, a i j = a i (r i) + ∑ j, erase a r i j :=
    Fin.sum_univ_succAbove _ (r i)
  have eq := s.area
  rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib,hr.2,Nat.succ_mul] at eq
  omega

variable {g : ι → Frame L (Fin (n+1))} {h : ι → Frame L (Fin n)}
  {q : (Fin (n+1) → L) →ₗ[L] (Fin n → L)}

theorem marked_step (s : Shape a (n+1) m) (r : ι → Fin (k+1)) (i : ι) :
    steps g a m i (r i) = flag (g i) ((marks s r i).val + 1) := by
  have := s.bound i (r i)
  rw [steps,prescribedPivots]
  congr 1
  dsimp only [marks]
  omega

theorem Balanced.forced (hr : Balanced a m r) (s : Shape a (n+1) m)
    (hq : Quotient g h (marks s r) q)
    {H : Submodule L (Fin (n+1) → L)} (sol : Solution g a m H) : q.ker ≤ H := by
  let A := fun i => steps g a m i (r i)
  have lower := Pieri.common_bound H A (fun i => k - (r i).val) Finset.univ (fun i _ => by
    have d := sol.2 i (r i)
    dsimp only [A]
    rw [sol.1]
    omega)
  rw [hr.1,sol.1] at lower
  have le : H ⊓ Finset.univ.inf A ≤ q.ker := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    apply hq.common
    intro i
    rw [← marked_step]
    exact (show Finset.univ.inf A ≤ A i from Finset.inf_le (Finset.mem_univ i)) hw.2
  have eq := eq_of_le_of_finrank_le le (by rw [ker_rank hq.onto]; omega)
  exact eq.symm.le.trans inf_le_left

end ThreePlane.Exchange.Simplify.Common
