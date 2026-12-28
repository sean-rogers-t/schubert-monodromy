module

public import ThreeGlobal.ExchangeLRResidue

/-! Encode an unsigned labeled subset sum as a signed subset sum.
One large digit for each input item forces exactly one choice per pair.
This proof uses a recursive gap instead of a positional numeral system.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

def subsets : List ℕ → ℤ → ℕ
  | [], x => if x = 0 then 1 else 0
  | a::t, x => subsets t x + subsets t (x-a)

theorem subsets_bound (l : List ℕ) (x : ℤ) : subsets l x ≤ 2^l.length := by
  induction l generalizing x with
  | nil => simp [subsets]; split <;> omega
  | cons a t ih =>
    rw [subsets,List.length_cons,pow_succ]
    have := ih x
    have := ih (x-a)
    omega

theorem outside (es : List ℕ) (x : ℤ) (h : x < 0 ∨ es.sum < x) : alt es x = 0 := by
  induction es generalizing x with
  | nil => rw [alt,ite_eq_right (by simp at h; omega)]
  | cons a t ih =>
    rw [List.sum_cons] at h
    rw [alt,ih x (by omega),ih (x-a) (by omega),sub_zero]

/-- R will be at least the sum of the possible label decrements plus
the initial target. The second component is a shift of the target. -/
def tag (R : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],0)
  | a::t =>
    let (es,c) := tag R t
    let w := es.sum + c + R + 2
    (w :: (w+a) :: es, w+c)

theorem tag_length (R : ℕ) (l : List ℕ) : (tag R l).1.length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [tag,List.length_cons,ih]
    omega

theorem tag_lower (R : ℕ) (l : List ℕ) : (tag R l).2 + l.sum ≤ (tag R l).1.sum := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [tag,List.sum_cons]
    omega

theorem tag_gt (R : ℕ) (l : List ℕ) : ∀ e ∈ (tag R l).1, 1 < e := by
  induction l with
  | nil => simp [tag]
  | cons a t ih =>
    simp only [tag,List.forall_mem_cons]
    exact ⟨by omega,by omega,ih⟩

theorem tag_correct (R : ℕ) (l : List ℕ) (x : ℤ)
    (lo : (l.sum : ℤ) - R ≤ x) (hi : x ≤ R) :
    alt (tag R l).1 ((tag R l).2+x) = (-1 : ℤ)^l.length * subsets l x := by
  induction l generalizing x with
  | nil => simp [tag,alt,subsets]
  | cons a t ih =>
    rw [List.sum_cons] at lo
    let es := (tag R t).1
    let c := (tag R t).2
    let w := es.sum + c + R + 2
    change alt (w :: (w+a) :: es) (((w+c : ℕ) : ℤ) + x) = _
    have first : (es.sum : ℤ) < (w+c : ℕ) + x := by unfold w; omega
    have last : ((w+c : ℕ) : ℤ) + x - w - (w+a : ℕ) < 0 := by unfold w; omega
    rw [alt,alt,alt,outside _ _ (.inr first),outside _ _ (.inl last)]
    rw [show ((w+c : ℕ) : ℤ) + x - (w+a : ℕ) = c + (x-a) by omega,
      show ((w+c : ℕ) : ℤ) + x - w = c + x by omega]
    dsimp only [es,c]
    rw [ih (x-a) (by omega) (by omega),ih x (by omega) hi,
      List.length_cons,pow_succ,subsets,Int.natCast_add,mul_neg_one,neg_mul,mul_add]
    omega

theorem tag_size (R : ℕ) (l : List ℕ) (le : l.sum ≤ R) :
    (tag R l).1.sum + (tag R l).2 + R + 2 ≤ 5^l.length * (R+2) := by
  induction l with
  | nil => simp [tag]
  | cons a t ih =>
    rw [List.sum_cons] at le
    have := ih (by omega)
    simp only [tag,List.sum_cons,List.length_cons,pow_succ',Nat.mul_assoc]
    omega

end ThreePlane.Compute.LR.Margins
