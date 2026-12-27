module

public import ThreeGlobal.ProfileSupportTest

/-!
# Disjointness and the staircase bound on partitions

The prescribed rank along a full arm counts the marks reached so far.
To fit two disjoint planes at every step, it suffices to check each mark
and the center. At the mark of row j the rank is j + 1, and doubling it
gives precisely the staircase bound on that row.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Pair

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The cumulative mark counts are nondecreasing all the way to the center. -/
theorem armRank_heights_mono (s : Shape a n m) (b : ArmArrow ι n) :
    armRank (heights s) k (armSource b) ≤ armRank (heights s) k (armTarget b) := by
  rcases b with ⟨i, _ | t⟩
  · exact count_le (mark s i) (Fin.last n)
  exact count_mono (mark s i) (Fin.castSucc_le_succ t)

/-- The center requires room for two k-planes. On an arm, a step of
positive rank is controlled by its last preceding mark. -/
theorem feasible_zero_iff (s : Shape a n m) :
    Feasible (heights s) k (fun _ => 0) ↔ k ≤ m ∧ ∀ i j, a i j + (j.val + 1) ≤ m := by
  have hn := s.size
  constructor
  · intro f
    have hc : k + k ≤ n := (f none).2
    refine ⟨by omega, fun i j => ?_⟩
    have hj : heights s i (mark s i j) + heights s i (mark s i j) ≤ (mark s i j).val :=
      (f (some (i,mark s i j))).2
    unfold heights at hj
    rw [count_mark (mark_strict s i)] at hj
    dsimp [mark, prescribedPivots] at hj
    omega
  rintro ⟨hk,hs⟩ v
  refine ⟨Nat.zero_le _, ?_⟩
  rcases v with _ | ⟨i,t⟩
  · change k + k ≤ n
    omega
  change count (mark s i) t + count (mark s i) t ≤ t.val
  by_cases hz : count (mark s i) t = 0
  · omega
  let j : Fin k := ⟨count (mark s i) t - 1, by have := count_le (mark s i) t; omega⟩
  have hl := (before_count (mark_strict s i) j t).mp (by dsimp [j]; omega)
  have hm : m + (j.val + 1) - a i j ≤ t.val := hl
  have he : j.val + 1 = count (mark s i) t := by dsimp [j]; omega
  have := hs i j
  omega

/-- For a square rectangle the condition on the center is automatic. -/
theorem feasible_zero_iff_staircase (s : Shape a n k) :
    Feasible (heights s) k (fun _ => 0) ↔ ∀ i j, a i j + (j.val + 1) ≤ k := by
  rw [feasible_zero_iff, and_iff_right le_rfl]

/-- The three dimension hypotheses for constructing an adapted second chain. -/
theorem disjoint_shape (s : Shape a n k) (stair : ∀ i j, a i j + (j.val + 1) ≤ k) :
    Feasible (heights s) k (fun _ => 0) ∧ n = k + k ∧
      ∀ b : ArmArrow ι n, armRank (heights s) k (armSource b) ≤
        armRank (heights s) k (armTarget b) :=
  ⟨(feasible_zero_iff_staircase s).mpr stair, s.size, armRank_heights_mono s⟩

namespace Gr510

/-- Nine conditions on Gr(5,10), with each partition padded to five rows. -/
def partitions : Fin 9 → Fin 5 → ℕ :=
  ![![4,0,0,0,0], ![4,0,0,0,0], ![4,0,0,0,0], ![1,1,1,1,0], ![1,1,1,0,0],
    ![2,0,0,0,0], ![2,0,0,0,0], ![1,0,0,0,0], ![1,0,0,0,0]]

theorem shape : Shape partitions 10 5 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem staircase : ∀ i j, partitions i j + (j.val + 1) ≤ 5 := by decide

theorem feasible : Feasible (heights shape) 5 (fun _ => 0) :=
  (feasible_zero_iff_staircase shape).mpr staircase

end Gr510

end ThreePlane.Profile
