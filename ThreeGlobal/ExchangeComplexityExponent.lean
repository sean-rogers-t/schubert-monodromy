module

public import ThreeGlobal.ExchangeComplexityLower

/-!
# The solver's charge has no constant polynomial exponent in the input size

Here size uses unary dimensions, label delimiters, row delimiters, and
all boxes. Even this large measure does not give a uniform polynomial
whose exponent is independent of the short side, with an arbitrary
prefactor depending on that side. This is a statement about this charge.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family
open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t u v b : ℕ} {x y z : Part k m}

open Entrance (raw)
open Complexity.Joint (spent)

/-- A generous input size, including widths in unary. -/
def volume (k m : ℕ) (l : List (List ℕ)) :=
  1+k+m+l.length + (l.map List.length).sum + (l.map List.sum).sum

theorem volume_bound (hk : 5 ≤ k) (hm : k+2*b ≤ m) :
    volume k m (raw k m b) ≤ 1+k+m + (k*m+b) + (k*m+b*k) + k*m := by
  rw [volume,raw_length,(Entrance.valid hk hm).2]
  have a : (List.map List.length (raw k m b)).sum ≤ k*m+b*k := by
    simp only [raw,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      List.length_replicate,List.length_cons,List.length_nil,nsmul_eq_mul,Nat.cast_id]
    rw [zero_add,mul_one]
    exact Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  omega

def stretch (k n : ℕ) := (k-2)^2*n
def widthOf (k n : ℕ) := k + 2*(2*stretch k n)
def exampleList (k n : ℕ) := raw k (widthOf k n) (2*stretch k n)

/-- Size of the linear parametrization, at scale one. -/
def multiplier (k : ℕ) :=
  let m := widthOf k 1
  let b := 2*stretch k 1
  1+k+m + (k*m+b) + (k*m+b*k) + k*m

theorem linear_size (hk : 5 ≤ k) {n : ℕ} (pos : 0 < n) :
    volume k (widthOf k n) (exampleList k n) ≤ multiplier k * n := by
  have left := volume_bound (m := widthOf k n) (b := 2*stretch k n) hk le_rfl
  have step : widthOf k n ≤ widthOf k 1 * n := by
    unfold widthOf stretch
    rw [Nat.add_mul]
    apply Nat.add_le_add (Nat.le_mul_of_pos_right k pos)
    exact le_of_eq (by ring)
  have grow : 2*stretch k n = 2*stretch k 1 * n := by unfold stretch; ring
  apply left.trans
  unfold multiplier
  dsimp only
  rw [grow]
  have km := Nat.mul_le_mul_left k step
  calc
    _ ≤ 1*n+k*n+widthOf k 1*n + (k*(widthOf k 1*n)+2*stretch k 1*n) +
        (k*(widthOf k 1*n)+2*stretch k 1*n*k) + k*(widthOf k 1*n) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
          (Nat.le_mul_of_pos_right _ pos)) step)
        (Nat.add_le_add_right km _)) (Nat.add_le_add_right km _)) km
    _ = _ := by ring

theorem structural_power (hk : 5 ≤ k) {n : ℕ} (pos : 0 < n) :
    n^(2*k-5) ≤ spent k (widthOf k n) (exampleList k n) := by
  have sq : 0 < (k-2)^2 := pow_pos (by omega) _
  have le : n ≤ stretch k n := Nat.le_mul_of_pos_left _ sq
  apply le_trans _ (lower (b := 2*stretch k n) hk (by omega) le_rfl le_rfl)
  rw [floorBill,show stretch k n / (k-2)^2 = n from Nat.mul_div_cancel_left _ sq,
    show 2*k-5 = 2*((k-2)-1)+1 by omega,pow_succ']
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem obstruction (p : ℕ) (C : ℕ → ℕ) (hk : 5 ≤ k) (gap : p < 2*k-5) :
    ∃ m l, k ≤ m ∧ ValidInput k m l ∧
      C k * (volume k m l)^p < spent k m l := by
  let n := C k * multiplier k ^ p + 1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨widthOf k n,exampleList k n,Nat.le_add_right ..,Entrance.valid hk le_rfl,?_⟩
  apply lt_of_lt_of_le _ (structural_power hk pos)
  calc
    _ ≤ C k * (multiplier k * n)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_size hk pos) _)
    _ = (C k * multiplier k ^ p) * n^p := by rw [mul_pow,Nat.mul_assoc]
    _ < n * n^p := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos pos _)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right pos gap

theorem no_uniform_exponent :
    ¬ ∃ (p : ℕ) (C : ℕ → ℕ), ∀ k m l, k ≤ m → ValidInput k m l →
      spent k m l ≤ C k * volume k m l ^ p := by
  rintro ⟨p,C,h⟩
  obtain ⟨m,l,side,val,big⟩ := obstruction (k := p+5) p C (by omega) (by omega)
  exact big.not_ge (h _ _ _ side val)

end ThreePlane.Compute.LR.Product.Atlas.Family
