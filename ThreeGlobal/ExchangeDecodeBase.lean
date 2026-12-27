module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Ordered counts for a tower of subset actions

Levels are listed from the innermost to the outermost, as in Tower.
The counts for the first level enumerate exchanges of one or more
letters. Every count at a later level picks up the size of the first
fiber as a factor.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

def levelCounts (N j : ℕ) : List ℕ :=
  (List.range j).map fun t => j.choose (t+1) * (N-j).choose (t+1)

def towerCounts : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (N,j)::xs => levelCounts N j ++ (towerCounts xs).map (fun c => N.choose j * c)

@[simp] theorem levelCounts_length (N j : ℕ) : (levelCounts N j).length = j := by
  rw [levelCounts,List.length_map,List.length_range]

theorem towerCounts_length (xs : List (ℕ × ℕ)) :
    (towerCounts xs).length = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    rw [towerCounts,List.length_append,List.length_map,levelCounts_length,ih]
    rfl

theorem levelCounts_pos {N j : ℕ} (hi : 2*j ≤ N) :
    ∀ c ∈ levelCounts N j, 0 < c := by
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have h := List.mem_range.mp ht
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem towerCounts_pos {xs : List (ℕ × ℕ)} (h : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    ∀ c ∈ towerCounts xs, 0 < c := by
  induction xs with
  | nil => simp [towerCounts]
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    obtain ⟨⟨_,hi⟩,tail⟩ := List.forall_mem_cons.mp h
    change 2*j ≤ N at hi
    intro c hc
    rw [towerCounts] at hc
    rcases List.mem_append.mp hc with u|v
    · exact levelCounts_pos hi _ u
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp v
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (ih tail d hd)

end ThreePlane.Exchange.Wreath
