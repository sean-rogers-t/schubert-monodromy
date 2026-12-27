module

public import ThreeGlobal.ExchangeDecodeBase
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Recovering the innermost level from at most two counts

Write v for the first count and w for the second, using zero if it
is absent. The divisibility v + 1 ∣ w detects the case of singletons.
In the other case the ratio 4w/v recovers the alphabet size. The
normalization 2j ≤ N then singles out the smaller quadratic root.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

def decodeAlphabet (v w : ℕ) : ℕ :=
  if v + 1 ∣ w then v + 1 else v + 1 - 4*w/v

def decodeLevel (cs : List ℕ) : ℕ × ℕ :=
  let v := cs.headD 0
  let N := decodeAlphabet v (cs.tail.headD 0)
  (N,(N - Nat.sqrt (N*N - 4*v))/2)

private theorem twice_choose_two (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

theorem four_second_count (a b : ℕ) :
    4 * (a.choose 2 * b.choose 2) = a*b * ((a-1)*(b-1)) := by
  calc
    _ = (a.choose 2 * 2) * (b.choose 2 * 2) := by ring
    _ = _ := by rw [twice_choose_two,twice_choose_two]; ring

private theorem product_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a-1)*(b-1) + (a+b) = a*b+1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.succ_sub_one,Nat.succ_sub_one]
      ring

theorem decodeAlphabet_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    decodeAlphabet (a*b) (a.choose 2 * b.choose 2) = a+b := by
  have id := product_pred (a := a) (b := b) (by omega) (by omega)
  have hm : 0 < (a-1)*(b-1) := Nat.mul_pos (by omega) (by omega)
  have hv : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have nd : ¬ a*b + 1 ∣ a.choose 2 * b.choose 2 := by
    intro h
    have u : a*b + 1 ∣ a*b * ((a-1)*(b-1)) := by
      rw [← four_second_count]
      exact dvd_mul_of_dvd_right h _
    have g := Nat.dvd_sub (dvd_mul_right (a*b+1) ((a-1)*(b-1))) u
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left] at g
    have := Nat.le_of_dvd hm g
    omega
  rw [decodeAlphabet,ite_eq_right nd,four_second_count,Nat.mul_div_cancel_left _ hv]
  omega

theorem smaller_root {N j : ℕ} (hi : 2*j ≤ N) :
    (N - Nat.sqrt (N*N - 4*(j*(N-j))))/2 = j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (2*j+r)*(2*j+r) = 4*(j*(j+r)) + r*r := by ring
  rw [e,show 2*j+r-j = j+r by omega,Nat.add_sub_cancel_left,Nat.sqrt_eq]
  omega

private theorem read_alphabet {N j : ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ N) (cs : List ℕ) :
    let counts := levelCounts N j ++ cs.map (fun c => N.choose j * c)
    counts.headD 0 = j*(N-j) ∧ decodeAlphabet (counts.headD 0) (counts.tail.headD 0) = N := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have h : N-1+1 = N := by omega
      simp only [levelCounts,List.range_succ_eq_map,List.range_zero,List.map_cons,
        List.map_nil,List.cons_append,List.nil_append,List.headD_cons,List.tail_cons,
        zero_add,Nat.choose_one_right,one_mul]
      have d : N ∣ (cs.map (fun c => N*c)).headD 0 := by
        cases cs <;> simp
      exact ⟨trivial,by rw [decodeAlphabet,h,ite_eq_left d]⟩
    | succ j =>
      simp only [levelCounts,List.range_succ_eq_map,List.map_cons,List.cons_append,
        List.headD_cons,List.tail_cons,zero_add,Nat.choose_one_right]
      exact ⟨trivial,(decodeAlphabet_pair (a := j+2) (b := N-(j+2)) (by omega) (by omega)).trans
        (Nat.add_sub_of_le (by omega))⟩

theorem decodeLevel_towerCounts {N j : ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ N)
    (xs : List (ℕ × ℕ)) : decodeLevel (towerCounts ((N,j)::xs)) = (N,j) := by
  obtain ⟨v,n⟩ := read_alphabet lo hi (towerCounts xs)
  rw [decodeLevel,towerCounts]
  dsimp only
  rw [n,v,smaller_root hi]

end ThreePlane.Exchange.Wreath
