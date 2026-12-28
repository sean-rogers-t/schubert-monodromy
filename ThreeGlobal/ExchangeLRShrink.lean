module

public import ThreeGlobal.ExchangeSimplify

/-!
# Input bounds through simplification

Deleting a row or column preserves the number of labels. Peeling an
extension removes four labels. Neither operation increases either side
of the rectangle. The row and column gap totals are bounded by the
number of labels times the corresponding side length.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Shrink

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

private theorem row_bounds {k m u v : ℕ} {l t : Partitions}
    (e : Simplify.row k m l = .next u v t) :
    u ≤ k ∧ v ≤ m ∧ t.length = l.length := by
  cases k with
  | zero => cases e
  | succ k =>
    dsimp only [Simplify.row] at e
    split at e
    · contradiction
    split at e
    · contradiction
    split at e
    · cases e
      exact ⟨Nat.le_succ _, le_rfl, by simp [Simplify.write]⟩
    contradiction

theorem step_bounds {k m u v : ℕ} {l t : Partitions}
    (e : Simplify.step k m l = .next u v t) :
    u ≤ k ∧ v ≤ m ∧ t.length ≤ l.length := by
  rw [Simplify.step] at e
  split at e
  · contradiction
  cases a : Simplify.row k m l <;> rw [a] at e
  case stop =>
    change (Simplify.row m k (Simplify.dual k m l)).transpose = .next u v t at e
    cases b : Simplify.row m k (Simplify.dual k m l) <;> rw [b] at e <;> cases e
    obtain ⟨hm,hk,len⟩ := row_bounds b
    exact ⟨hk,hm,by simpa [Simplify.dual,Simplify.write] using len.le⟩
  case empty => cases e
  case next =>
    cases e
    obtain ⟨hk,hm,len⟩ := row_bounds a
    exact ⟨hk,hm,len.le⟩

theorem peel_bounds {k m : ℕ} {l : Partitions} {p : Peel}
    (e : peel k m l = some p) :
    p.rows ≤ k ∧ p.cols ≤ m ∧ p.rest.length ≤ l.length := by
  obtain ⟨_,_,hr,hc,perm⟩ := peel_sound e
  have len := perm.length_eq
  simp only [added,List.length_cons] at len
  omega

private theorem sum_map_le {l : Partitions} {d : ℕ} {f : List ℕ → ℕ}
    (h : ∀ x ∈ l, f x ≤ d) : (l.map f).sum ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ d]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem gaps_sum {k m : ℕ} {l : Partitions} (v : ValidInput k m l) :
    (l.map fun x => x[0]?.getD 0 - x[1]?.getD 0).sum ≤ l.length * m ∧
    (l.map fun x => x.count 1).sum ≤ l.length * k := by
  constructor
  · apply sum_map_le
    intro x hx
    apply (Nat.sub_le _ _).trans
    cases x with
    | nil => exact Nat.zero_le _
    | cons a t => exact (v.1 _ hx).2.1 a (List.mem_cons_self ..)
  apply sum_map_le
  intro x hx
  exact (List.count_le_length ..).trans (v.1 x hx).1

end ThreePlane.Compute.LR.Shrink
