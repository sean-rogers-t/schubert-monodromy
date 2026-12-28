module

public import ThreeGlobal.ExchangeLRTags

/-! The exact numerical reduction. The source counts subsets of labeled
positions, including when two supplied weights happen to be equal. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

theorem columns_sum (M : ℕ) (hm : 0 < M) (es : List ℕ) (h : ∀ e ∈ es, 0 < e) :
    (columns M es).sum + (es.length+1) = M * (es.sum + 1) := by
  induction es with
  | nil => simp [columns]; omega
  | cons e es ih =>
    have pos := Nat.mul_pos hm (h e (List.mem_cons_self ..))
    have step := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    change ((M*e-1) :: columns M es).sum + _ = _
    rw [List.sum_cons,List.sum_cons,List.length_cons,Nat.add_assoc e,Nat.mul_add]
    omega

def modulus (l : List ℕ) := 2^(l.length+1)
def encoding (l : List ℕ) (t : ℕ) := tag (l.sum+t) l
def scale (l : List ℕ) := (2*l.length).factorial * modulus l
def caps (l : List ℕ) (t : ℕ) := columns (scale l) (encoding l t).1
def first (l : List ℕ) (t : ℕ) := scale l * ((encoding l t).2 + t)
def last (l : List ℕ) (t : ℕ) := (caps l t).sum - first l t

theorem scale_gt (l : List ℕ) : 2*l.length + 1 < scale l := by
  have le : 2*l.length + 2 ≤ modulus l := by
    unfold modulus
    rw [pow_succ]
    have h := Nat.lt_two_pow_self (n := l.length)
    omega
  exact le.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

theorem enc_pos (l : List ℕ) (t : ℕ) :
    ∀ e ∈ (encoding l t).1, 0 < e := fun e h => Nat.lt_trans Nat.one_pos (tag_gt _ _ e h)

theorem caps_sum (l : List ℕ) (t : ℕ) :
    (caps l t).sum + (2*l.length+1) = scale l * ((encoding l t).1.sum + 1) := by
  have gt := scale_gt l
  have eq := columns_sum _ (by omega : 0 < scale l) _ (enc_pos l t)
  rw [show (encoding l t).1.length = 2*l.length from tag_length ..] at eq
  exact eq

theorem balanced (l : List ℕ) (t : ℕ) (ht : t ≤ l.sum) :
    (caps l t).sum = first l t + last l t ∧ 0 < last l t := by
  have low : (encoding l t).2 + l.sum ≤ (encoding l t).1.sum := tag_lower ..
  have left := Nat.mul_le_mul_left (scale l)
    (show (encoding l t).2 + t ≤ (encoding l t).1.sum by omega)
  have total := caps_sum l t
  rw [Nat.mul_succ] at total
  have gt := scale_gt l
  unfold last first
  omega

def extract (l : List ℕ) (D : ℕ) : ℕ :=
  (((-1 : ℤ)^l.length * D) % modulus l).toNat

/-- Exactly one table count suffices. Taking the least nonnegative
residue of the signed degree recovers the number of labeled subsets. -/
theorem extract_eq (l : List ℕ) (t : ℕ) :
    extract l (Nat.card (Tables (first l t) (caps l t))) = subsets l t := by
  have pos : 0 < modulus l := Nat.pow_pos (by decide)
  have eq := residue_tables _ (enc_pos l t) _ pos ((encoding l t).2+t)
  dsimp only at eq
  rw [show (encoding l t).1.length = 2*l.length from tag_length ..,Int.natCast_add] at eq
  have code : alt (encoding l t).1 ((encoding l t).2+(t : ℤ)) =
      (-1 : ℤ)^l.length * subsets l t := tag_correct _ _ _ (by omega) (by omega)
  rw [code] at eq
  have v := eq.mul_left ((-1 : ℤ)^l.length)
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at v
  have short : (subsets l t : ℤ) < modulus l := by
    have b := subsets_bound l t
    unfold modulus
    have := Nat.pow_lt_pow_succ (a := 2) (n := l.length) (by decide)
    omega
  unfold extract first caps scale
  rw [v.eq,Int.emod_eq_of_lt (by omega) short,Int.toNat_natCast]

end ThreePlane.Compute.LR.Margins
