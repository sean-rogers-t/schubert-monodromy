module

public import ThreeGlobal.ExchangeLRPivot
public import ThreeGlobal.ExchangeLRAnswer

/-!
# Adaptive signed expansion at the distance to the boundary

The default pivot is one largest weight, removed once. Zero gaps
are removed before planning. This route competes with all three
previous methods and retains their simultaneous charge bounds.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Pivot

open Signed Signed.MITM

def peak (t : List ℕ) := (Live.stats t).peak

theorem peak_mem (t : List ℕ) (ht : t ≠ []) : peak t ∈ t := by
  induction t with
  | nil => contradiction
  | cons a l ih =>
    change max a (peak l) ∈ a :: l
    by_cases le : peak l ≤ a
    · rw [max_eq_left le]; exact List.mem_cons_self ..
    have h : l ≠ [] := by rintro rfl; exact le (Nat.zero_le _)
    rw [max_eq_right (le_of_not_ge le)]
    exact List.mem_cons_of_mem _ (ih h)

def tail (t : List ℕ) := t.erase (peak t)
def slack (t : List ℕ) := t.sum/2 - peak t
def smallGaps (t : List ℕ) := active (slack t) (tail t)

theorem tail_length (t : List ℕ) (ht : t ≠ []) : (tail t).length+1 = t.length :=
  (List.perm_cons_erase (peak_mem t ht)).length_eq.symm

theorem expand (t : List ℕ) (ht : 3 ≤ t.length) (even : t.sum % 2 = 0)
    (feasible : peak t ≤ t.sum / 2) :
    diff (kernel (t.length-1)) (smallGaps t) (slack t) = (count t : ℤ) := by
  have ne : t ≠ [] := by rintro rfl; simp at ht
  have len := tail_length t ne
  have p : t.Perm (peak t :: tail t) := List.perm_cons_erase (peak_mem t ne)
  have total := p.sum_eq
  rw [List.sum_cons] at total
  have ok : tail t ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
  rw [show t.length-1 = (tail t).length by omega,count_perm p]
  exact count_active (peak t) (slack t) (tail t) ok (by unfold slack; omega)

inductive Method where
  | standard
  | zero
  | grouped
  | split
  deriving DecidableEq, Repr

def choose (t : List ℕ) : Method :=
  if t.length < 3 then .standard
  else if t.sum % 2 ≠ 0 ∨ t.sum/2 < peak t then .zero
  else
    let uv := Plan.sizes (blocks (smallGaps t))
    let a := uv.1 * uv.2 * (t.length-1)
    let b := (uv.1+uv.2) * (t.length-1)
    if Plan.charge t ≤ min a b then .standard
    else if a ≤ b then .grouped else .split

def evaluate (t : List ℕ) : ℕ :=
  match choose t with
  | .standard => Plan.byRoute (Plan.route t) t
  | .zero => 0
  | .grouped => (grouped (kernel (t.length-1)) (smallGaps t) (slack t)).toNat
  | .split => (atCenter (smallGaps t) (slack t) (t.length-3)).toNat

theorem evaluate_eq (t : List ℕ) : evaluate t = count t := by
  rw [evaluate,choose]
  dsimp only
  split_ifs <;> dsimp only
  · exact Plan.byRoute_eq ..
  · symm
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨w,eq,_,bound⟩ := (coeff_pos_iff 0 t).mp pos
    have b : peak t ≤ w := (Live.peak_le_iff ..).mpr bound
    omega
  · exact Plan.byRoute_eq ..
  · rw [grouped_eq,expand t (by omega) (by omega) (by omega),Int.toNat_natCast]
  rw [atCenter_eq,show t.length-3+2 = t.length-1 by omega,
    expand t (by omega) (by omega) (by omega),Int.toNat_natCast]

def solve (l : List ℕ) : ℕ := evaluate (l.filter (0 < ·))

theorem solve_eq (l : List ℕ) : solve l = count l := by
  rw [solve,evaluate_eq,count_filter_pos]

def charge (t : List ℕ) : ℕ :=
  match choose t with
  | .standard => Plan.charge t
  | .zero => 0
  | .grouped => work (smallGaps t) * (t.length-1)
  | .split => traffic (smallGaps t) * (t.length-1)

theorem choose_eq (t : List ℕ) :
    choose t =
      if t.length < 3 then .standard
      else if t.sum % 2 ≠ 0 ∨ t.sum/2 < peak t then .zero
      else if Plan.charge t ≤ min (work (smallGaps t) * (t.length-1))
          (traffic (smallGaps t) * (t.length-1)) then .standard
      else if work (smallGaps t) * (t.length-1) ≤ traffic (smallGaps t) * (t.length-1)
        then .grouped else .split := by
  simp only [choose,Plan.sizes_eq,product,traffic]
  rfl

theorem charge_le (t : List ℕ) : charge t ≤ Plan.charge t := by
  rw [charge,choose_eq]
  split_ifs <;> dsimp only <;> omega

theorem active_bound (t : List ℕ) (ht : 3 ≤ t.length) :
    charge t ≤ work (smallGaps t) * (t.length-1) ∧
    charge t ≤ traffic (smallGaps t) * (t.length-1) := by
  rw [charge,choose_eq]
  split_ifs <;> dsimp only <;> omega

end ThreePlane.Compute.LR.Pivot
