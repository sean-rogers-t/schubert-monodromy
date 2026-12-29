module

public import ThreeGlobal.ExchangeComplexityEmission

/-! Charge the two diagnostics of Trace.combined over every raw input. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension Trace

def cap (a N D : ℕ) :=
  max (flat (if a = 0 then 0 else N) D) (billAt a N D + listed a N D)

def bound (k m d : ℕ) := Trace.depth k m d * cap (min k m) (k+m) d

variable {l : Partitions}

theorem inner (hk : k ≤ a) (hn : k+m ≤ N) (hd : l.length ≤ D) :
    dpCharge k m l + emittedCore k m l ≤ cap a N D := by
  rw [dpCharge,emittedCore]
  split <;> split
  · exact Nat.zero_le _
  · grind
  · grind
  exact (Nat.add_le_add (bill_bound _ (Equiv.refl _) hk hn hd)
    (emitted_bound _ (Equiv.refl _) hk hn hd)).trans (le_max_right ..)

theorem job {j : Job} (h : Within a N D j.k j.m j.l) :
    price j + emitted j ≤ cap a N D := by
  obtain ⟨side,dim,len⟩ := h
  rw [price,emitted]
  split
  next e => simp [e]
  next e =>
    have gaps := Shrink.gaps_sum ((validate_iff_validInput ..).mp e)
    simp only [e,Option.isSome_none,Bool.false_eq_true,false_or]
    split
    next hk =>
      rw [ite_eq_left (by exact Or.inl hk),Nat.add_zero]
      exact (selected_le (by simpa only [rowWeights,List.length_map] using len)
        (gaps.1.trans (Nat.mul_le_mul len (show j.m ≤ (if a = 0 then 0 else N)
          by split <;> omega)))).trans (le_max_left ..)
    next hk =>
      split
      next hm =>
        rw [ite_eq_left (by exact Or.inr (Or.inl hm)),Nat.add_zero]
        exact (selected_le (by simpa only [colWeights,List.length_map] using len)
          (gaps.2.trans (Nat.mul_le_mul len (show j.k ≤ (if a = 0 then 0 else N)
            by split <;> omega)))).trans (le_max_left ..)
      next hm =>
        split
        next row => simp [row]
        next row =>
          split
          next col => simp [col]
          next col =>
            simp only [hk,hm,row,col,false_or,orientCharge,e]
            split
            · apply inner (by omega) (by omega)
              simpa only [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn] using len
            exact inner (by omega) dim len

theorem sum_pair {J : Type} (l : List J) (u v : J → ℕ) {B : ℕ}
    (h : ∀ j ∈ l, u j + v j ≤ B) :
    (l.map u).sum + (l.map v).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ B,add_add_add_comm]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih (fun _ hj => h _ (List.mem_cons_of_mem _ hj)))

theorem total (k m : ℕ) (l : Partitions) :
    Pivot.total k m l + Trace.candidates k m l ≤ bound k m l.length := by
  have h := main_le k m l
  apply (Nat.add_le_add_right (Pivot.total_le k m l) _).trans
  exact (sum_pair _ price emitted fun j hj => job (h.2 j hj)).trans (Nat.mul_le_mul_right _ h.1)

/-- Joint bound including attempted pairs, support additions, degree additions,
arm nodes and emissions before compression. -/
theorem combined (k m : ℕ) (l : Partitions) :
    Pivot.algorithm k m l = classify k m l ∧
    Pivot.total k m l + Trace.candidates k m l ≤
      min (bound k m l.length)
        ((sideFactor (min k m)+candidateFactor (min k m)) * (l.length+1)^2 *
          (k+m+1)^(2*heightLimit (min k m))) :=
  ⟨(Trace.combined ..).1,le_min (total ..) (Trace.combined ..).2⟩

end ThreePlane.Compute.LR.Complexity
