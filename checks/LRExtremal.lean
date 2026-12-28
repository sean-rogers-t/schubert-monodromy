import checks.LRMonodromy
import ThreeGlobal.ExchangeLRAlgorithm

/-! Test the optimized front end and the sharp bound on the actual flags. -/

noncomputable section
namespace OrdinarySchubert.Partitions.LRExtremal

open ThreePlane.Compute

theorem all_inputs : Correct LR.Pivot.algorithm Answer.invalid Answer.zero Answer.positive := by
  rw [show LR.Pivot.algorithm = LR.algorithm from
    funext fun k => funext fun m => funext (LR.Pivot.algorithm_eq k m)]
  exact LRFull.all_inputs

variable (K : Type) [Field K] [CharZero K] {k m A h : ℕ}
    {l : List (List ℕ)} {t : List ℕ}

def extremal (d h : ℕ) (t : List ℕ) : Prop :=
  d ≤ (h+(t.length-2)).choose (t.length-2) ∧
  (d = (h+(t.length-2)).choose (t.length-2) ↔ ∀ x ∈ t, h ≤ x)

theorem rows (v : Fits 2 m l)
    (p : (LR.rowWeights l).Perm (A :: t)) (len : 2 ≤ t.length) (eq : t.sum = A+2*h) :
    Finite (Points K 2 m l) ∧ extremal (Nat.card (Points K 2 m l)) h t ∧
      ∀ g, Image K 2 m l g := by
  obtain ⟨fin,d,sym⟩ := LRFull.rows K m l v
  refine ⟨fin,?_,sym⟩
  rw [d,LR.Plan.solve_eq]
  change extremal (LR.count (LR.rowWeights l)) h t
  rw [LR.count_perm p]
  exact ⟨LR.Pivot.upper A h t len eq,LR.Pivot.sharp A h t len eq⟩

theorem columns (v : Fits k 2 l)
    (p : (LR.colWeights l).Perm (A :: t)) (len : 2 ≤ t.length) (eq : t.sum = A+2*h) :
    Finite (Points K k 2 l) ∧ extremal (Nat.card (Points K k 2 l)) h t ∧
      ∀ g, Image K k 2 l g := by
  obtain ⟨fin,d,sym⟩ := LRFull.columns K k l v
  refine ⟨fin,?_,sym⟩
  rw [d,LR.Plan.solve_eq]
  change extremal (LR.count (LR.colWeights l)) h t
  rw [LR.count_perm p]
  exact ⟨LR.Pivot.upper A h t len eq,LR.Pivot.sharp A h t len eq⟩

#print axioms all_inputs
#print axioms rows
#print axioms columns

end OrdinarySchubert.Partitions.LRExtremal
