module

public import ThreeGlobal.ExchangeLRChoicesPath
public import Mathlib.Data.List.OfFn

/-!
# Generating the assignments on one fixed arm

A terminal source uses the given center as its next dimension.
All other sources use the dimension just selected above them.
Finished assignments are stored as arrays for indexed reads.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Choices

open ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} {n : ℕ}

def next (u : Fin n → ℤ) (z : ℤ) (i : Fin n) : ℤ :=
  if h : i.val+1 < n then u ⟨i.val+1,h⟩ else z

theorem next_last (u : Fin (n+1) → ℤ) (z : ℤ) :
    next u z (Fin.last n) = z := by simp [next]

theorem next_cast (u : Fin (n+1) → ℤ) (z : ℤ) (j : Fin n) :
    next u z j.castSucc = u j.succ := by
  rw [next,dite_eq_left (by simp)]
  rfl

theorem next_prefix (u : Fin (n+1) → ℤ) (j : Fin n) :
    next (fun i => u i.castSucc) (u (Fin.last n)) j = u j.succ := by
  rw [next]
  split
  · rfl
  next h => exact congrArg u (Fin.ext (by simp; omega))

theorem legal_ofFn (rules : Fin n → Rule) (u : Fin n → ℤ) (z : ℤ)
    (ok : ∀ j, (rules j).Allows (u j) (next u z j)) :
    Legal (List.ofFn rules).reverse (List.ofFn u).reverse z := by
  induction n generalizing z with
  | zero => exact .nil z
  | succ n ih =>
    have last := ok (Fin.last n)
    rw [next_last] at last
    rw [List.ofFn_succ',List.ofFn_succ' u,List.concat_eq_append,List.concat_eq_append,
      List.reverse_append,List.reverse_append]
    refine .cons last (ih _ _ _ ?_)
    intro j
    have h := ok j.castSucc
    rw [next_cast] at h
    rw [next_prefix]
    exact h

def pack (n : ℕ) (xs : List ℤ) : Fin n → ℤ :=
  let a := xs.toArray
  fun j => a[j.val]?.getD 0

theorem pack_ofFn (u : Fin n → ℤ) : pack n (List.ofFn u) = u := by
  funext j
  simp [pack]

def assignments (rules : Fin n → Rule) (z : ℤ) : List (Fin n → ℤ) :=
  (paths (forward (List.ofFn rules).reverse) z []).map (pack n)

theorem mem_assignments {rules : Fin n → Rule} {z : ℤ} (u : Fin n → ℤ)
    (ok : ∀ j, (rules j).Allows (u j) (next u z j)) : u ∈ assignments rules z := by
  have h := (legal_ofFn rules u z ok).forward.mem_paths []
  rw [List.reverse_reverse,List.append_nil] at h
  exact List.mem_map.mpr ⟨_,h,pack_ofFn u⟩

def arrow (i : ι) : Fin (n+1) → ArmArrow ι n :=
  Fin.lastCases (i,none) (fun j => (i,some j))

def arm (f : ArmArrow ι n → Rule) (z : ℤ) (i : ι) : List (Fin (n+1) → ℤ) :=
  assignments (fun j => f (arrow i j)) z

theorem mem_arm (f : ArmArrow ι n → Rule) (x : VectorZ ι n)
    (ok : ∀ b, (f b).Allows (x (armSource b)) (x (armTarget b))) (i : ι) :
    (fun j => x (some (i,j))) ∈ arm f (x none) i := by
  apply mem_assignments
  intro j
  cases j using Fin.lastCases with
  | last =>
    rw [next_last]
    simp only [arrow, Fin.lastCases_last]
    exact ok (i,none)
  | cast j =>
    rw [next_cast]
    simp only [arrow, Fin.lastCases_castSucc]
    exact ok (i,some j)

end ThreePlane.Compute.LR.Choices
