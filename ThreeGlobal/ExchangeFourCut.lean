module

public import ThreeGlobal.ExchangePieriGeometry
public import ThreeGlobal.ExchangeSimplifyCommonAction

/-! Deleting one selected column per partition in a two-row problem.
If the marked heights sum to two and the removed positions have total
cost m in width m+1, the generic degree is unchanged by the forced line
theorem applied to the dual. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

def cut (a : ι → Fin 2 → ℕ) (r : ι → Fin (m+1)) : ι → Fin 2 → ℕ :=
  fun i => transpose 2 (erase (fun j => transpose (m+1) (a j)) r i)

def legal (a : ι → Fin 2 → ℕ) (r : ι → Fin (m+1)) : Prop :=
  ThreePlane.Exchange.Simplify.Common.Balanced (fun j => transpose (m+1) (a j)) 2 r

variable {r : ι → Fin (m+1)}

theorem cut_degree (K : Type) [Field K] [CharZero K] (s : Shape a (n+1) (m+1))
    (hr : legal a r) :
    Shape (cut a r) n m ∧ genericDegree K (n+1) (m+1) a = genericDegree K n m (cut a r) := by
  unfold legal at hr
  have b := transpose_shape s
  have d := hr.shape b
  exact ⟨transpose_shape d, (dual_degree K s.size s.rows s.bound).trans
    ((hr.degree K b).trans (dual_degree K d.size d.rows d.bound))⟩

theorem cut_entry (s : Shape a n (m+1)) (r : ι → Fin (m+1)) (i : ι) (j : Fin 2) :
    cut a r i j + (if (r i).val < a i j then 1 else 0) = a i j := by
  have e := congrFun (transpose_transpose (s.rows i) (s.bound i)) j
  refine Eq.trans ?_ e
  have sum (x : Fin (m+1) → ℕ) :
      transpose 2 (fun t => x ((r i).succAbove t)) j +
        (if j.val < x (r i) then 1 else 0) = transpose 2 x j := by
    rw [transpose,transpose,Finset.card_filter,Finset.card_filter,add_comm]
    exact (Fin.sum_univ_succAbove (fun t => if j.val < x t then (1:ℕ) else 0) (r i)).symm
  have q := sum (transpose (m+1) (a i))
  simp only [lt_transpose_iff (s.rows i)] at q
  exact q

theorem height (x : Fin 2 → ℕ) (j : Fin (m+1)) :
    transpose (m+1) x j = (if j.val < x 0 then 1 else 0) +
      (if j.val < x 1 then 1 else 0) := by
  rw [transpose,Finset.card_filter,Fin.sum_univ_two]

end ThreePlane.Compute.Four
