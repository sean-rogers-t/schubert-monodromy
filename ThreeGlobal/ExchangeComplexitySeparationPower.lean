module

public import ThreeGlobal.ExchangeComplexitySeparationActual
public import ThreeGlobal.ExchangeComplexityExponent

/-!
# A growing exponent from one executed bucket filter loop

For the family at fixed k the unary volume is O(n), while the right
bucket scans at center two already inspect at least n^(2k−5) entries.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open Entrance (raw)
open Product.Atlas.Family (volume volume_bound stretch widthOf exampleList
  multiplier linear_size floorBill)

variable {k n : ℕ}

/-- Number of right tests logged at center two of the first meeting. -/
def atTwo (log : Log) : ℕ := (log.map fun p => if p.1 = 2 then p.2 else 0).sum

theorem le_atTwo (log : Log) {c : ℕ} (h : (2,c) ∈ log) : c ≤ atTwo log := by
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  exact List.mem_map.mpr ⟨(2,c),h,rfl⟩

theorem actual_power (hk : 5 ≤ k) (pos : 0 < n) :
    n^(2*k-5) ≤ atTwo (witnessed (B := 2*stretch k n) (m := widthOf k n) hk le_rfl).1 := by
  have sq : 0 < (k-2)^2 := pow_pos (by omega) _
  have le : n ≤ stretch k n := Nat.le_mul_of_pos_left _ sq
  have wide : 9 ≤ widthOf k n := by unfold widthOf; omega
  obtain ⟨_,_,c,hit,lower⟩ := actual (B := 2*stretch k n) hk le_rfl wide le_rfl
  apply le_trans _ (lower.trans (le_atTwo _ hit))
  rw [floorBill,show stretch k n / (k-2)^2 = n from Nat.mul_div_cancel_left _ sq,
    show 2*k-5 = 2*((k-2)-1)+1 by omega,pow_succ']
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- This speaks only about the measured requests of this solver. -/
theorem obstruction (p : ℕ) (C : ℕ → ℕ) (hk : 5 ≤ k) (gap : p < 2*k-5) :
    ∃ m B, ∃ hm : k+2*B ≤ m, ValidInput k m (raw k m B) ∧
      C k * (volume k m (raw k m B))^p < atTwo (witnessed hk hm).1 := by
  let n := C k * multiplier k ^ p + 1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨widthOf k n,2*stretch k n,le_rfl,Entrance.valid hk le_rfl,?_⟩
  apply lt_of_lt_of_le _ (actual_power hk pos)
  calc
    _ ≤ C k * (multiplier k * n)^p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_size hk pos) _)
    _ = (C k * multiplier k ^ p) * n^p := by rw [mul_pow,Nat.mul_assoc]
    _ < n * n^p := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos pos _)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right pos gap

theorem no_uniform_exponent :
    ¬ ∃ (p : ℕ) (C : ℕ → ℕ), ∀ k m B (hk : 5 ≤ k) (hm : k+2*B ≤ m),
      atTwo (witnessed hk hm).1 ≤ C k * volume k m (raw k m B) ^ p := by
  rintro ⟨p,C,h⟩
  obtain ⟨m,B,hm,_,big⟩ := obstruction (k := p+5) p C (by omega) (by omega)
  exact big.not_ge (h _ _ _ (by omega) hm)

end ThreePlane.Compute.LR.Separation
