module

public import ThreeGlobal.ExchangeLRBoxes
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Int

/-!
# Recover a signed subset count from a table count

Scale every bound plus one by d! times the desired modulus.
The last column makes the cumulative difference an exact equality test.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

open Signed

def alt : List ℕ → ℤ → ℤ
  | [], z => if z = 0 then 1 else 0
  | a::t, z => alt t z - alt t (z-a)

def columns (M : ℕ) (es : List ℕ) := (es ++ [1]).map fun e => M*e-1

theorem columns_length (M : ℕ) (es : List ℕ) : (columns M es).length = es.length + 1 := by
  simp [columns]

private theorem fact (d M t : ℕ) :
    (M*t+d).descFactorial d ≡ d.factorial [MOD M] := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.succ_descFactorial_succ,Nat.factorial_succ]
    have p := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M t)).add_right (d+1)
    rw [Nat.zero_add,← Nat.add_assoc] at p
    exact p.mul ih

theorem residue (d p t : ℕ) :
    ((d.factorial*p)*t+d).choose d ≡ 1 [MOD p] := by
  apply Nat.ModEq.mul_left_cancel' d.factorial_ne_zero
  rw [← Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_one]
  exact fact d _ _

private theorem floor_value (d p : ℕ) (pos : 0 < p) (x : ℤ) :
    kernel (d+2) ((d.factorial*p : ℕ) * x) ≡
      (if x < 0 then 0 else 1) [ZMOD (p : ℤ)] := by
  have mul : (0 : ℤ) < (d.factorial*p : ℕ) := by
    have h := Nat.mul_pos (Nat.factorial_pos d) pos
    omega
  rw [kernel]
  by_cases neg : x < 0
  · rw [ite_eq_left neg,ite_eq_left (mul_neg_of_pos_of_neg mul neg)]
  have hx := le_of_not_gt neg
  rw [ite_eq_right neg,ite_eq_right (not_lt_of_ge (mul_nonneg mul.le hx)),
    show ((d.factorial*p : ℕ) * x : ℤ).toNat = d.factorial*p*x.toNat by
      rw [Int.toNat_mul (by omega) hx,Int.toNat_natCast]]
  exact_mod_cast residue d p x.toNat

private theorem offset (M a : ℕ) (pm : 0 < M) (ha : 0 < a) (x : ℤ) :
    (M : ℤ) * x - ((M*a-1 : ℕ) : ℤ) - 1 = (M : ℤ) * (x-a) := by
  rw [Int.ofNat_sub (Nat.mul_pos pm ha),Int.natCast_mul,mul_sub]
  omega

theorem scale_diff (d p : ℕ) (pos : 0 < p) (es : List ℕ) (h : ∀ e ∈ es, 0 < e) (x : ℤ) :
    let M := d.factorial * p
    diff (kernel (d+2)) (columns M es) (M*x) ≡ alt es x [ZMOD (p : ℤ)] := by
  have pm := Nat.mul_pos (Nat.factorial_pos d) pos
  induction es generalizing x with
  | nil =>
    simp only [columns,List.nil_append,List.map_cons,List.map_nil,diff,alt]
    rw [offset _ _ pm Nat.one_pos]
    have r := (floor_value d p pos x).sub (floor_value d p pos (x-1))
    convert r using 1
    split_ifs <;> omega
  | cons a es ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := fun e he => h e (List.mem_cons_of_mem a he)
    simp only [columns,List.cons_append,List.map_cons,diff,alt]
    rw [offset _ _ pm ha]
    exact (ih ht x).sub (ih ht (x-a))

theorem residue_tables (es : List ℕ) (h : ∀ e ∈ es, 0 < e) (p : ℕ) (pos : 0 < p) (t : ℕ) :
    let M := es.length.factorial * p
    (Nat.card (Tables (M*t) (columns M es)) : ℤ) ≡ alt es t [ZMOD (p : ℤ)] := by
  intro M
  rw [inclusion,columns_length,Int.natCast_mul]
  exact scale_diff es.length p pos es h t

end ThreePlane.Compute.LR.Margins
