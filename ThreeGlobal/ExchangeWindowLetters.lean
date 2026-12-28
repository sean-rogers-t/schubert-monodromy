module

public import ThreeGlobal.ExchangeEliminateBinary

/-! Read one alphabet up to the precision supplied by the permitted
number of simultaneous solutions. No tested union asks for more than
that many vertices. Indices in the list of symbols start at zero. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Compute.Eliminate

abbrev Probe := ℕ → ℕ → ℕ → Bool

variable {N L j : ℕ}

def atIndex (bs : List ℕ) (i : ℕ) := (bs[i]?).getD 0

/-- A candidate union of size q+1 consists of q/j disjoint sets
and a last set adding q%j+1 new letters. -/
def fits (test : Probe) (L j : ℕ) (bs : List ℕ) (u : ℕ) : Bool :=
  if u ≤ L*j then
    if u ≤ 2*j then true
    else
      let q := u-1
      test (atIndex bs (j-1)) (atIndex bs (q%j)) (q/j-1)
  else false

def letters (test : Probe) (L j : ℕ) (bs : List ℕ) : ℕ :=
  (binary (fits test L j bs) (L*j)).1

theorem division {u : ℕ} (lo : 1 ≤ j) (big : 2*j < u) (le : u ≤ L*j) :
    (u-1)%j < j ∧ (u-1)/j-1+2 ≤ L ∧
    ((u-1)/j-1+1)*j+((u-1)%j+1) = u := by
  have low := (Nat.le_div_iff_mul_le lo).mpr (show 2*j ≤ u-1 by omega)
  have hi := (Nat.div_lt_iff_lt_mul lo).mpr (show u-1 < L*j by omega)
  refine ⟨Nat.mod_lt _ lo,by omega,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ (u-1)/j by omega),Nat.mul_comm]
  have := Nat.div_add_mod (u-1) j
  omega

theorem fits_iff {test : Probe} {bs : List ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ N)
    (spec : ∀ i < j, ∀ t, t+2 ≤ L →
       (test (atIndex bs (j-1)) (atIndex bs i) t = true ↔ (t+1)*j+(i+1) ≤ N))
    (u : ℕ) : fits test L j bs u = true ↔ u ≤ min N (L*j) := by
  rw [fits,le_min_iff]
  split
  next ok =>
    split
    next small => exact iff_of_true rfl ⟨small.trans hi,ok⟩
    next big =>
      obtain ⟨m,b,e⟩ := division lo (lt_of_not_ge big) ok
      exact (spec _ m _ b).trans (by rw [e,and_iff_left ok])
  next bad => simp [bad]

theorem letters_eq {test : Probe} {bs : List ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ N)
    (spec : ∀ i < j, ∀ t, t+2 ≤ L →
       (test (atIndex bs (j-1)) (atIndex bs i) t = true ↔ (t+1)*j+(i+1) ≤ N)) :
    letters test L j bs = min N (L*j) :=
  (binary_spec (fits_iff lo hi spec) (min_le_right _ _)).1

end ThreePlane.Exchange.Wreath.Local
