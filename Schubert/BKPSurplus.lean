module

public import Schubert.BKPPropagation
public import Schubert.BKPTrail

/-! # A cancellation-free test for strict increases -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

/-- Weight of a local transition after propagating the marked box. -/
def loss (p : ℕ) : Mat k m := E p + H p * U - U * H p

/-- Sum over all positions for a replacement by a local transition. -/
def gain : {s : ℕ} → (Fin s → ℕ) → Mat k m
  | 0, _ => 0
  | n+1, b =>
    let c := fun j : Fin n => b j.succ
    loss (b 0) * product c + H (b 0) * gain c

theorem gain_eq (c : Fin s → ℕ) :
    (gain c : Mat k m) = excess c + product c * U - U * product c := by
  induction s with
  | zero => simp [gain,excess,product_zero]
  | succ s ih =>
    rw [gain,excess,product_succ,loss]
    dsimp only
    rw [ih]
    noncomm_ring

theorem gain_end (c : Fin s → ℕ) (x : Shape k m) :
    gain c x (rect k m) = excess c x (rect k m) - (U * product c : Mat k m) x (rect k m) := by
  rw [gain_eq,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply]
  simp [U_rect]

theorem weight_nonneg (c : Fin s → ℕ) (x y : Shape k m) : 0 ≤ product c x y := by
  rw [product_trail]
  exact Int.natCast_nonneg _

theorem ordinary_nonneg (p : ℕ) (x y : Shape k m) : 0 ≤ H p x y := by
  simp only [H,Matrix.of_apply]
  split <;> omega

theorem gain_nonneg (c : Fin s → ℕ) (x y : Shape k m) : 0 ≤ gain c x y := by
  induction s generalizing x with
  | zero => simp [gain]
  | succ s ih =>
    rw [gain,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (defect_nonneg _ _ _) (weight_nonneg _ _ _)) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (ordinary_nonneg _ _ _) (ih _ _))

/-- A path with one positive transition and ordinary strips on both
sides. The suffix can be empty. -/
def Witness : {s : ℕ} → (Fin s → ℕ) → Shape k m → Shape k m → Prop
  | 0, _, _, _ => False
  | n+1, b, x, y =>
    let c := fun j : Fin n => b j.succ
    (∃ z, 0 < loss (b 0) x z ∧ Nonempty (Alternant.Trail z.val y.val c)) ∨
    (∃ z, Step (b 0) x z ∧ Witness c z y)

private theorem mul_positive {M N : Mat k m} (x y : Shape k m)
    (hm : ∀ z, 0 ≤ M x z) (hn : ∀ z, 0 ≤ N z y) :
    0 < (M * N) x y ↔ ∃ z, 0 < M x z ∧ 0 < N z y := by
  rw [Matrix.mul_apply]
  constructor
  · intro h
    by_contra! bad
    have e : ∑ z, M x z * N z y = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases l : 0 < M x z
      · rw [le_antisymm (bad z l) (hn z),mul_zero]
      rw [le_antisymm (not_lt.mp l) (hm z),zero_mul]
    omega
  rintro ⟨z,a,b⟩
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hm l) (hn l))
    ⟨z,Finset.mem_univ _,mul_pos a b⟩

private theorem add_pos_iff_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a+b ↔ 0 < a ∨ 0 < b := by omega

theorem gain_positive (c : Fin s → ℕ) (x y : Shape k m) :
    0 < gain c x y ↔ Witness c x y := by
  induction s generalizing x with
  | zero => simp [gain,Witness]
  | succ s ih =>
    rw [gain,Witness,Matrix.add_apply]
    dsimp only
    rw [add_pos_iff_of_nonneg (by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun _ _ =>
          mul_nonneg (defect_nonneg _ _ _) (weight_nonneg _ _ _))
      (by rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun _ _ =>
            mul_nonneg (ordinary_nonneg _ _ _) (gain_nonneg _ _ _)),
      mul_positive (M:=loss (c 0)) (N:=product (fun i : Fin s => c i.succ)) x y
        (fun _ => defect_nonneg _ _ _) (fun _ => weight_nonneg _ _ _),
      mul_positive (M:=H (c 0)) (N:=gain (fun i : Fin s => c i.succ)) x y
        (fun _ => ordinary_nonneg _ _ _) (fun _ => gain_nonneg _ _ _)]
    refine or_congr (exists_congr fun z => ?_) (exists_congr fun z => ?_)
    · simp [product_trail,Fintype.card_pos_iff]
    rw [ih,H,Matrix.of_apply]
    split <;> simp_all

end Schubert.KP
