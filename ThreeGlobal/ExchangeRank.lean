module

public import ThreeGlobal.ExchangeBase

/-!
# Rank calculus for subrepresentations of the full star
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ} {ar : ι → Arrows n L}
  {A B C : Packet ι n L}

theorem bot_preserved (ar : ι → Arrows n L) : preserved ar ⊥ := by
  intro _ x hx
  change x = 0 at hx
  rw [hx, Matrix.mulVec_zero]
  exact Submodule.zero_mem _

theorem top_preserved (ar : ι → Arrows n L) : preserved ar ⊤ :=
  fun _ _ _ => Submodule.mem_top

@[simp] theorem rk_bot : rk (⊥ : Packet ι n L) = 0 := by
  funext v
  simp [rk]

@[simp] theorem rk_top : rk (⊤ : Packet ι n L) = dims ι n := by
  funext v
  simp [rk,dims]

theorem rk_nonneg (A : Packet ι n L) : 0 ≤ rk A :=
  fun _ => Int.natCast_nonneg _

theorem rk_mono (h : A ≤ B) : rk A ≤ rk B :=
  fun v => Int.ofNat_le.mpr (Submodule.finrank_mono (h v))

theorem eq_of_rk_le (h : A ≤ B) (e : rk B ≤ rk A) : A = B := by
  funext v
  exact Submodule.eq_of_le_of_finrank_eq (h v)
    (le_antisymm (Submodule.finrank_mono (h v)) (Int.ofNat_le.mp (e v)))

theorem rk_mod (A B : Packet ι n L) :
    rk (A ⊔ B) + rk (A ⊓ B) = rk A + rk B := by
  funext v
  simpa only [Pi.add_apply, rk, Pi.sup_apply, Pi.inf_apply, Nat.cast_add] using
    congrArg (fun r : ℕ => (r : ℤ)) (Submodule.finrank_sup_add_finrank_inf_eq (A v) (B v))

theorem rk_sup (A B : Packet ι n L) : rk (A ⊔ B) = rk A + rk B - rk (A ⊓ B) :=
  eq_sub_of_add_eq (rk_mod A B)

theorem rk_inf (A B : Packet ι n L) : rk (A ⊓ B) = rk A + rk B - rk (A ⊔ B) :=
  eq_sub_of_add_eq ((add_comm _ _).trans (rk_mod A B))

theorem rk_sup_sub (A B : Packet ι n L) : rk (A ⊔ B) - rk A = rk B - rk (A ⊓ B) := by
  rw [rk_sup]
  abel

theorem mod_sup_inf {A B : Packet ι n L} (C : Packet ι n L) (h : A ≤ B) :
    (A ⊔ C) ⊓ B = A ⊔ (C ⊓ B) := by
  funext v
  exact sup_inf_assoc_of_le (C v) (h v)

theorem mod_inf_sup {A B : Packet ι n L} (C : Packet ι n L) (h : A ≤ B) :
    B ⊓ C ⊔ A = B ⊓ (C ⊔ A) := by
  funext v
  exact inf_sup_assoc_of_le (C v) (h v)

variable [Fintype ι]

theorem add_left (x y z : VectorZ ι n) : euler (x+y) z = euler x z + euler y z := by
  simp only [euler, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

theorem add_right (x y z : VectorZ ι n) : euler x (y+z) = euler x y + euler x z := by
  simp only [euler, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem sub_left (x y z : VectorZ ι n) : euler (x-y) z = euler x z - euler y z := by
  simp only [euler, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  abel

theorem sub_right (x y z : VectorZ ι n) : euler x (y-z) = euler x y - euler x z := by
  simp only [euler, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

@[simp] theorem zero_left (x : VectorZ ι n) : euler 0 x = 0 := by simp [euler]
@[simp] theorem zero_right (x : VectorZ ι n) : euler x 0 = 0 := by simp [euler]

theorem rk_mod_left (A B : Packet ι n L) (x : VectorZ ι n) :
    euler (rk (A ⊔ B)) x + euler (rk (A ⊓ B)) x = euler (rk A) x + euler (rk B) x := by
  rw [← add_left, rk_mod, add_left]

theorem rk_mod_right (A B : Packet ι n L) (x : VectorZ ι n) :
    euler x (dims ι n - rk (A ⊔ B)) + euler x (dims ι n - rk (A ⊓ B)) =
    euler x (dims ι n - rk A) + euler x (dims ι n - rk B) := by
  rw [← add_right, ← add_right, sub_add_sub_comm, rk_mod, ← sub_add_sub_comm]

end ThreePlane.Exchange
