module

public import ThreeGlobal.ExchangeLRFastVolume

/-! Cumulative candidate bound for the entire generic LR monodromy recursion. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {p : ι → Fin k → ℕ}

/-- A diagnostic. This forces even those centers which the algorithm
is entitled to skip. It need not be evaluated to run the classifier. -/
def candidates (s : Shape p n m) (e : Fin d ≃ ι) :=
  ((trace s e).map (volume e)).sum

def budget (k m d : ℕ) : ℕ :=
  (depth k m d - 1) * (3 * (k+m+1) * amount (k+m) d (rowBound k m d))

/-- At fixed k the right side has polynomial growth in m and d.
It counts emitted candidate states before compression. It does not
charge individual arithmetic, hash table or memory operations. -/
theorem candidates_le (s : Shape p n m) (e : Fin d ≃ ι) :
    candidates s e ≤ budget k m d := by
  let B := 3 * (n+1) * amount n d (rowBound k m d)
  have bound (x) (hx : x ∈ trace s e) : volume e x ≤ B := by
    obtain ⟨o,_,many,b⟩ := trace_bound s e hx
    exact volume_le e o many b
  have step (l : List (VectorZ ι n)) (sub : l ⊆ trace s e) :
      (l.map (volume e)).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ B]
      exact Nat.add_le_add (bound x (sub List.mem_cons_self))
        (ih fun _ hz => sub (List.mem_cons_of_mem _ hz))
  apply (step (trace s e) (fun _ h => h)).trans
  apply (Nat.mul_le_mul_right B (trace_length s e)).trans
  unfold B budget
  rw [s.size]


end ThreePlane.Compute.LR.Fast
