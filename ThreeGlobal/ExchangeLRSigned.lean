module

public import ThreeGlobal.ExchangeLRGrouped
public import ThreeGlobal.ExchangeLRSignedValue
public import ThreeGlobal.ExchangeLRPathCost

/-! A choice between a signed evaluation at one argument and the parity scan. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

def binomial (l : List ℕ) : ℕ :=
  if l.isEmpty then 1 else
  if l.sum % 2 = 0 then (grouped (kernel l.length) l (l.sum / 2 : ℕ)).toNat else 0

theorem binomial_eq (l : List ℕ) : binomial l = count l := by
  rw [← direct_eq]
  simp only [binomial,grouped_eq,direct,value]

def choose (l : List ℕ) : ℕ :=
  if work l ≤ l.sum then binomial l else fastCount l

def adaptive (l : List ℕ) : ℕ :=
  choose (l.filter (0 < ·))

theorem choose_eq (l : List ℕ) : choose l = count l := by
  simp [choose,binomial_eq,fastCount_eq]

theorem adaptive_eq (l : List ℕ) : adaptive l = count l := by
  rw [adaptive,choose_eq,count_filter_pos]

theorem work_le_degrees (l : List ℕ) :
    work l ≤ (l.length + 1)^l.toFinset.card := by
  rw [work_eq,← Finset.prod_const]
  exact Finset.prod_le_prod fun _ _ => Nat.add_le_add_right (List.count_le_length ..) _

/-- In the binomial branch charge the number of calls to the kernel
times the list length. In the array branch charge the number of
iterations. These are recurrence bounds, excluding preprocessing. -/
def charge (l : List ℕ) : ℕ :=
  if work l ≤ l.sum then (metered (kernel l.length) l (l.sum / 2 : ℕ)).2 * l.length
  else (meteredTable l).2

theorem charge_bound (l : List ℕ) :
    charge l ≤ min (l.sum + 1) (work l) * l.length := by
  rw [charge]
  split
  next h =>
    rw [metered_eq,min_eq_right (by omega)]
  next h =>
    rw [min_eq_left (by omega)]
    exact iterations_le l

theorem charge_degrees (l : List ℕ) :
    charge l ≤ (l.length + 1)^l.toFinset.card * l.length :=
  (charge_bound l).trans (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (work_le_degrees l)))

end ThreePlane.Compute.LR.Signed
