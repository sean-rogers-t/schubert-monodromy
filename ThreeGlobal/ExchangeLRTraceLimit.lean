module

public import ThreeGlobal.ExchangeLRCallTrace
public import ThreeGlobal.ExchangeLRShrink

/-! The fallback call count is bounded by both the short side and the number of flags. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Trace

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

variable {a N d : ℕ}

structure Within (a N d k m : ℕ) (l : Partitions) : Prop where
  side : min k m ≤ a
  dim : k + m ≤ N
  flags : l.length ≤ d

theorem Within.step {k m u v : ℕ} {l t : Partitions} (h : Within a N d k m l)
    (e : u ≤ k ∧ v ≤ m ∧ t.length ≤ l.length) : Within a N d u v t :=
  ⟨(min_le_min e.1 e.2.1).trans h.side,(Nat.add_le_add e.1 e.2.1).trans h.dim,e.2.2.trans h.flags⟩

def Limit (a N d bound : ℕ) (r : Report) : Prop :=
  r.2.length ≤ bound ∧ ∀ j ∈ r.2, Within a N d j.k j.m j.l

theorem Limit.more {r : Report} {c b : ℕ} (h : Limit a N d c r) (e : c ≤ b) :
    Limit a N d b r := ⟨h.1.trans e,h.2⟩

theorem record_le {k m : ℕ} {l : Partitions} (h : Within a N d k m l) :
    Limit a N d 1 (record k m l) := by
  simp only [Limit,record,List.length_cons,List.length_nil,List.mem_singleton,forall_eq]
  exact ⟨le_rfl,h⟩

theorem simplify_le (n k m : ℕ) (l : Partitions) (h : Within a N d k m l) :
    Limit a N d 1 (simplify n k m l) := by
  induction n generalizing k m l with
  | zero => exact record_le h
  | succ n ih =>
    rw [simplify]
    cases e : Simplify.step k m l with
    | stop => exact record_le h
    | empty => simp [Limit]
    | next => exact ih _ _ _ (h.step (Shrink.step_bounds e))

theorem fallback_le (n k m : ℕ) (l : Partitions) (h : Within a N d k m l) :
    Limit a N d 1 (fallback n k m l) := by
  rw [fallback]
  cases validate k m l
  · exact simplify_le _ _ _ _ h
  simp [Limit]

def depth (k m d : ℕ) := min (min k m / 2) (d/4) + 1

theorem peel_lt {k m : ℕ} {l : Partitions} {p : Peel} (e : peel k m l = some p) :
    depth p.rows p.cols p.rest.length + 1 ≤ depth k m l.length := by
  obtain ⟨_,_,_,_,perm⟩ := peel_sound e
  have len := perm.length_eq
  simp only [added,List.length_cons] at len
  unfold depth
  omega

theorem wrap_le (n fuel k m : ℕ) (l : Partitions) (h : Within a N d k m l) :
    Limit a N d (depth k m l.length) (wrap n fuel k m l) := by
  induction fuel generalizing k m l with
  | zero => exact (fallback_le n k m l h).more (Nat.succ_pos _)
  | succ fuel ih =>
    rw [wrap]
    split
    · simp [Limit]
    cases e : peel k m l with
    | none => exact (fallback_le n k m l h).more (Nat.succ_pos _)
    | some p =>
      have small := ih p.rows p.cols p.rest (h.step (Shrink.peel_bounds e))
      have big := fallback_le n k m l h
      have lt := peel_lt e
      dsimp only
      split
      · exact ⟨small.1.trans (by omega),small.2⟩
      refine ⟨?_,?_⟩
      · dsimp only
        rw [List.length_append]
        exact (Nat.add_le_add small.1 big.1).trans lt
      intro j hj
      rcases List.mem_append.mp hj with x|x
      · exact small.2 j x
      exact big.2 j x

theorem main_le (k m : ℕ) (l : Partitions) :
    Limit (min k m) (k+m) l.length (depth k m l.length) (main k m l) := by
  rw [main]
  split
  · simp only [Limit,List.length_cons,List.length_nil,List.mem_singleton,forall_eq]
    exact ⟨Nat.succ_pos _,le_rfl,le_rfl,le_rfl⟩
  dsimp only
  split
  · simp [Limit]
  simpa only [List.length_map] using wrap_le (a := min k m) (N := k+m) (d := l.length)
    (k+m+1) (k+m+1) k m (l.map trim) ⟨le_rfl,le_rfl,by simp⟩

end ThreePlane.Compute.LR.Trace
