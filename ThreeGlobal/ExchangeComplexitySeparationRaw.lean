module

public import ThreeGlobal.ExchangeComplexitySeparationSearch
public import ThreeGlobal.ExchangeComplexityEntrance

/-!
# Single boxes followed by equal width-two rectangles

The first meeting search tests center two and fails there. This includes
the actual saturation and both memoized profiles in that call.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
open Entrance (raw)

variable {k m B : ℕ}

def allowance (u : List ℕ) := if u = [1] then 0 else 2

private theorem two_ne_one (h : ℕ) : List.replicate h 2 ≠ [1] := by
  intro eq
  have one : 1 ∈ List.replicate h 2 := by rw [eq]; simp
  exact (by decide : (1 : ℕ) ≠ 2) (List.mem_replicate.mp one).2

def widths (k m B : ℕ) (i : Fin (raw k m B).length) :=
  allowance ((raw k m B).get i)

theorem widths_sum (k m B : ℕ) : ∑ i, widths k m B i = 2*B := by
  have eq : ∑ i, widths k m B i = ((raw k m B).map allowance).sum := by
    rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
    rfl
  rw [eq]
  simp [raw,allowance,two_ne_one,List.sum_replicate,Nat.mul_comm]

theorem widths_width (k m B : ℕ) : Width (rows k (raw k m B)) (widths k m B) := by
  intro i j
  rcases Entrance.label ((raw k m B).get_mem i) with h|h
  · rw [rows,widths,h]
    by_cases zero : j.val = 0
    · simp [zero,allowance]
    simp only [List.getElem?_eq_none (show [1].length ≤ j.val by simp; omega),
      Option.getD_none,Nat.zero_le]
  rw [rows,widths,h,allowance,ite_eq_right (two_ne_one _),List.getElem?_replicate]
  split <;> simp

variable (kernel : Packed.Kernel)

theorem raw_search (s : Shape (rows k (raw k m B)) (k+m) m) (hk : 2 ≤ k)
    (room : k + 2*B ≤ m) :
    search kernel (Equiv.refl _) (initial (Equiv.refl _) (ranks (heights s) k)) =
      ((List.range (k-2+1)).reverse.map Nat.cast,
        Packed.select kernel (DP.meetings (ranks (heights s) k)) (Equiv.refl _) 0) :=
  full_search kernel _ s (widths_width k m B) (by rw [widths_sum]; exact room) hk

/-- The center two trial is invoked in the first base search, and fails. -/
theorem raw_two (s : Shape (rows k (raw k m B)) (k+m) m) (hk : 4 ≤ k)
    (room : k + 2*B ≤ m) :
    let e := Equiv.refl (Fin (raw k m B).length)
    let r := initial e (ranks (heights s) k)
    2 ∈ (search kernel e r).1 ∧
      (Joint.Fast.meetMin r none ≤ 2 ∧ 2 ≤ r none - 2) ∧
      probe kernel e r 2 = Packed.select kernel (DP.meetings r) e 2 ∧
      Packed.select kernel (DP.meetings r) e 2 = none := by
  let e := Equiv.refl (Fin (raw k m B).length)
  have sum : k + ∑ i, widths k m B i ≤ m := by rw [widths_sum]; exact room
  have hit := tested kernel e s (widths_width k m B) sum (a := 2) (by decide) (by omega)
  refine ⟨hit.1, hit.2.1, hit.2.2, ?_⟩
  rw [initial_eq]
  exact miss kernel s (widths_width k m B) sum e (by decide) (by omega)

/-- The selector's own two dimension checks succeed, so it calls
the packed dynamic program. No completed state attains the target. -/
theorem raw_best (s : Shape (rows k (raw k m B)) (k+m) m) (hk : 4 ≤ k)
    (room : k + 2*B ≤ m) :
    let e := Equiv.refl (Fin (raw k m B).length)
    let r := initial e (ranks (heights s) k)
    let T := DP.meetings r
    2 ∈ (search kernel e r).1 ∧
      (T.first.center 2 ∧ T.second.center 2) ∧
      Packed.best kernel (T.offered 2) (DP.labels e) (T.total 2) = none := by
  obtain ⟨hit,_,_,failed⟩ := raw_two kernel s hk room
  dsimp only
  refine ⟨hit,?_⟩
  rw [initial_eq] at failed ⊢
  let T := DP.meetings (ranks (heights s) k)
  have guards : T.first.center 2 ∧ T.second.center 2 := by
    change (0 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ k) ∧
      (0 ≤ (k : ℤ) - 2 ∧ (k : ℤ) - 2 ≤ ((k+m : ℕ) : ℤ) - k)
    omega
  rw [Packed.select,ite_eq_left guards,Option.map_eq_none_iff] at failed
  exact ⟨guards,failed⟩

end ThreePlane.Compute.LR.Separation
