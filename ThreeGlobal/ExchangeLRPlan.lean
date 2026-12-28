module

public import ThreeGlobal.ExchangeLRLive
public import ThreeGlobal.ExchangeLRSweepSize

/-!
# Choosing a two-row algorithm without computing any candidate answers

The two split loads can be predicted by multiplying the factors
of the shorter side while walking the groups once from right to left.
The full grouped product has their product as its cost in leaves.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Plan

open Signed Signed.MITM

def sizes : List Group → ℕ × ℕ
  | [] => (1,1)
  | p::ps =>
    let t := sizes ps
    if t.1 ≤ t.2 then ((p.2+1)*t.1,t.2) else (t.1,(p.2+1)*t.2)

theorem sizes_eq (ps : List Group) :
    sizes ps = (size (halves ps).1,size (halves ps).2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [sizes,ih,halves]
    dsimp only
    split <;> rfl

inductive Route where
  | scan
  | grouped
  | split
  deriving Repr, DecidableEq

def pick (v x y : ℕ) : Route :=
  if v ≤ min x y then .scan else if x ≤ y then .grouped else .split

def byRoute (r : Route) (l : List ℕ) : ℕ :=
  match r with
  | .scan => Live.solve l
  | .grouped => binomial l
  | .split => meet l

theorem byRoute_eq (r : Route) (l : List ℕ) : byRoute r l = count l := by
  cases r <;> simp [byRoute,Live.solve_eq,binomial_eq,meet_eq]

def route (l : List ℕ) : Route :=
  let uv := sizes (blocks l)
  pick (Live.charge l) (uv.1 * uv.2 * l.length) ((uv.1 + uv.2) * l.length)

/-- The list here contains only *weights*. Zeros can be omitted after
validation even if the original partition was nonempty. -/
def solve (t : List ℕ) : ℕ :=
  let l := t.filter (0 < ·)
  byRoute (route l) l

theorem solve_eq (t : List ℕ) : solve t = count t := by
  simp only [solve,byRoute_eq,count_filter_pos]

theorem output_bits (t : List ℕ) : (solve t).log2+1 ≤ inputBits t + 1 := by
  rw [solve_eq,← Signed.adaptive_eq]
  exact adaptive_size t

theorem route_eq (l : List ℕ) :
    route l = pick (Live.charge l) (work l * l.length) (traffic l * l.length) := by
  simp only [route,sizes_eq,product,traffic]
  rfl

/-- The scan charges entries and seed visits. The grouped sum charges
p per leaf. The split method charges p per event including unused fuel.
Sorting, planning, memory management and bit-level costs are separate. -/
def charge (l : List ℕ) : ℕ :=
  match route l with
  | .scan => Live.charge l
  | .grouped => work l * l.length
  | .split => traffic l * l.length

theorem charge_eq (l : List ℕ) :
    charge l = min (Live.charge l) (min (work l) (traffic l) * l.length) := by
  have distribute (a b c : ℕ) : min a b * c = min (a*c) (b*c) := by
    rcases Nat.le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_right _ h)]
    rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_right _ h)]
  rw [charge,route_eq,pick,distribute]
  split_ifs <;> dsimp only <;> omega

theorem simultaneous (l : List ℕ) :
    charge l ≤ (2*l.length+1) * min (count l) (l.sum / 4 + 1) ∧
    charge l ≤ work l * l.length ∧
    charge l ≤ traffic l * l.length := by
  rw [charge_eq]
  refine ⟨(min_le_left ..).trans ?_, (min_le_right ..).trans (Nat.mul_le_mul_right _
    (min_le_left ..)),(min_le_right ..).trans (Nat.mul_le_mul_right _ (min_le_right ..))⟩
  exact (Live.charge_le_width _).trans (Nat.mul_le_mul_left _
    (le_min (Live.width_le _) (Live.width_le_sum _)))

theorem square (l : List ℕ) (K : ℕ) (pos : 1 ≤ K)
    (h : ∀ a ∈ l, l.count a + 1 ≤ K) :
    charge l ^ 2 ≤ 4 * K * work l * l.length ^ 2 := by
  refine (Nat.pow_le_pow_left (simultaneous l).2.2 2).trans ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (traffic_sq l K pos h)

end ThreePlane.Compute.LR.Plan
