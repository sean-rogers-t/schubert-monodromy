module

public import ThreeGlobal.ExchangeTightNumeric
public import ThreeGlobal.ExchangeAlgorithmWrapComplete
public import ThreeGlobal.ExchangeWindowAlgorithm

/-! Actual partitions in height four with the same degree, the same
ambient space and the same number of independent flags. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Compute ThreePlane.Compute.LocalTests
open ThreePlane.Exchange.Algorithm.Extension

def eight (u v : ℕ) : Partitions :=
  [[u+u+v],[u+u+v],[v,v,v],[v,v,v],[u],[u],[u],[u]]

variable {u v n : ℕ}

theorem eight_positive (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (eight u v).length = 8 ∧ ∀ p ∈ eight u v, 0 < p.sum := by
  simp [eight]
  omega

theorem eight_built (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Built 4 (2*(u+v)) (eight u v) [(u+1,1),(v+1,1)] := by
  have b : Built 0 0 [] [] := .start (by simp [ValidInput]) (.inl rfl)
  have c := (b.extend (j := 1) le_rfl hu).extend (j := 1) le_rfl hv
  have m : 0+(u+u)+(v+v) = 2*(u+v) := by omega
  rw [m,min_eq_left hu,min_eq_left hv,Nat.add_comm 1 u,Nat.add_comm 1 v] at c
  simp only [added,Nat.zero_add] at c
  exact c

theorem eight_answer (hu : 1 ≤ u) (hv : 1 ≤ v) :
    classify 4 (2*(u+v)) (eight u v) =
      .positive ((u+1)*(v+1)) [(u+1,1),(v+1,1)] := by
  rw [← fast_eq,(eight_built hu hv).fast]
  simp [towerDegree,Nat.choose_one_right]

theorem eight_pair (h : 2 ≤ n) :
    classify 4 (4*n-2) (eight (n-1) n) = .positive (n*(n+1)) (forwardLevels n) ∧
    classify 4 (4*n-2) (eight n (n-1)) = .positive (n*(n+1)) (reverseLevels n) := by
  have a := eight_answer (u := n-1) (v := n) (by omega) (by omega)
  have b := eight_answer (u := n) (v := n-1) (by omega) (by omega)
  rw [show 2*(n-1+n) = 4*n-2 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at a
  rw [show 2*(n+(n-1)) = 4*n-2 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n),
    Nat.mul_comm (n+1) n] at b
  exact ⟨a,b⟩

end ThreePlane.Exchange.Wreath.Local
