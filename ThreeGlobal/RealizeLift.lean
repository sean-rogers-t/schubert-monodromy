module

public import ThreeGlobal.RealizeObserver

/-!
# Lifts of a shear to the field of solutions

Taking a sufficiently divisible parameter and then a power of its
lift makes every solution coordinate fixed, with the desired original
shear on the parameters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial Equiv

variable {K U L Y J : Type} [Field K] [Field L] {obs : Y → J → L}
  {τ σ : L ≃+* L} {r s : Perm Y} {t u : K}
  {T : (U → K) →ₗ[K] (U → K)} {w : MvPolynomial U K →+* L}

theorem Reads.mul (a : Reads obs τ r) (b : Reads obs σ s) : Reads obs (τ*σ) (r*s) := by
  intro y j
  change τ (σ (obs y j)) = obs (r (s y)) j
  rw [b y,a (s y)]

theorem Reads.pow (a : Reads obs τ r) (n : ℕ) : Reads obs (τ^n) (r^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
  | succ n h => rw [pow_succ,pow_succ]; exact h.mul a

def Lift (w : MvPolynomial U K →+* L) (T : (U → K) →ₗ[K] (U → K)) (t : K)
    (τ : L ≃+* L) : Prop :=
  ∀ P Q, (∀ x : U → K, eval x Q = eval (x+t • T x) P) → τ (w P) = w Q

variable [Fintype U]

theorem Lift.mul (nil : ∀ x, T (T x) = 0) (a : Lift w T t τ) (b : Lift w T u σ) :
    Lift w T (t+u) (τ*σ) := by
  intro P Q h
  obtain ⟨R,hr⟩ := polynomial_linear (LinearMap.id + u • T) P
  change τ (σ (w P)) = w Q
  rw [b P R hr]
  apply a
  intro x
  rw [h,hr]
  change eval (x + (t+u) • T x) P = eval ((x+t • T x)+u • T (x+t • T x)) P
  rw [map_add,map_smul,nil,smul_zero,add_zero,add_smul,add_assoc]

theorem Lift.pow [Infinite K] (nil : ∀ x, T (T x) = 0) (a : Lift w T t τ) (n : ℕ) :
    Lift w T ((n : K)*t) (τ^n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    intro P Q h
    have eq : Q = P := MvPolynomial.funext fun x => by rw [h,zero_smul,add_zero]
    rw [eq]
    rfl
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact Lift.mul nil h a

theorem lift_fixing [CharZero K] [Infinite K] [Finite Y] (nil : ∀ x, T (T x) = 0)
    (move : ∀ t, ∃ τ r, Lift w T t τ ∧ Reads obs τ r) (t : K) :
    ∃ τ, Lift w T t τ ∧ Reads obs τ 1 := by
  let := Fintype.ofFinite (Perm Y)
  let n := Fintype.card (Perm Y)
  have pos : n ≠ 0 := Fintype.card_pos.ne'
  have ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr pos
  obtain ⟨τ,r,ht,hr⟩ := move (t / n)
  refine ⟨τ^n,?_,?_⟩
  · simpa only [mul_div_cancel₀ t ne] using Lift.pow nil ht n
  rw [← pow_card_eq_one (x := r)]
  exact hr.pow n

end ThreePlane.Exchange.Realize
