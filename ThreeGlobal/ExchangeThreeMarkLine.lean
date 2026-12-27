module

public import ThreeGlobal.ExchangeGaugeRules

/-!
# Propagation from an injective specialized Hom test

A polynomial family of intertwiners vanishes identically if the Hom
space vanishes in the fiber over zero. At the first possibly nonzero
coefficient the equations only involve the two constant families.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

open Polynomial

private theorem coeff_lead (p q : L[X]) (k : ℕ) (h : ∀ m < k, p.coeff m = 0) :
    (p * q).coeff k = p.coeff k * eval 0 q := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (k,0) (by simp),← coeff_zero_eq_eval_zero]
  rintro ⟨i,j⟩ hij ne
  simp only [Finset.mem_antidiagonal] at hij
  simp only [ne_eq,Prod.mk.injEq,not_and] at ne
  rw [h i (by omega), zero_mul]

private theorem coeff_left {i j l : Type} [Fintype j] (P : Matrix i j L[X])
    (Q : Matrix j l L[X]) (k : ℕ) (h : ∀ m < k, P.map (fun p => p.coeff m) = 0) :
    (P * Q).map (fun p => p.coeff k) =
      P.map (fun p => p.coeff k) * Q.map (evalRingHom 0) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.mul_apply]
  change lcoeff L k _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => coeff_lead _ _ k
    (fun m hm => congrArg (fun M => M x z) (h m hm))

private theorem coeff_right {i j l : Type} [Fintype j] (P : Matrix i j L[X])
    (Q : Matrix j l L[X]) (k : ℕ) (h : ∀ m < k, Q.map (fun p => p.coeff m) = 0) :
    (P * Q).map (fun p => p.coeff k) =
      P.map (evalRingHom 0) * Q.map (fun p => p.coeff k) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.mul_apply]
  change lcoeff L k _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, mul_comm ((evalRingHom 0) _)]
  exact coeff_lead _ _ k (fun m hm => congrArg (fun M => M z y) (h m hm))

theorem rigid_line (U : Family a L[X]) (V : Family b L[X]) (Z : VertexMaps a b L[X])
    (h : ∀ X, Intertwines (fun e => (U e).map (evalRingHom 0))
      (fun e => (V e).map (evalRingHom 0)) (X : VertexMaps a b L) → X = 0)
    (w : ∀ e, Z (armTarget e) * U e = V e * Z (armSource e)) :
    Z = 0 := by
  have key (k : ℕ) : (fun v => (Z v).map (fun p => p.coeff k)) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      apply h
      intro e
      rw [← coeff_left _ _ k (fun m hm => congrFun (ih m hm) _),
        ← coeff_right _ _ k (fun m hm => congrFun (ih m hm) _), w]
  funext v
  ext i j k
  rw [Pi.zero_apply,Matrix.zero_apply,coeff_zero]
  exact congrArg (fun X => X v i j) (key k)

end ThreePlane.Exchange.Triple
