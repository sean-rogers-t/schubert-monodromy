module

public import ThreeGlobal.RealizePullback

/-!
# Rational functions descending along a map of parameter sets

Agreement on a nonempty open set suffices. Clearing denominators
extends the cross-multiplied identity to every parameter value,
including degenerate matrices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial IsFractionRing

variable {K U B : Type} [Field K] {T : (U → K) →ₗ[K] (U → K)}
  {P Q : MvPolynomial U K} {π : (U → K) → B}

def Descends (π : (U → K) → B) (P Q : MvPolynomial U K) : Prop :=
  ∃ R : MvPolynomial U K, R ≠ 0 ∧
    ∀ x y, eval x R ≠ 0 → eval y R ≠ 0 → π x = π y →
    eval x P * eval y Q = eval x Q * eval y P

theorem Descends.line [Fintype U] [Infinite K] (h : Descends π P Q)
    (nil : ∀ x, T (T x) = 0) (fixed : ∀ x (t : K), π (x+t • T x) = π x) :
    RationalLine P Q T := by
  obtain ⟨R,nz,hR⟩ := h
  intro x t
  let D : (U → K) →ₗ[K] (U → K) := LinearMap.id + t • T
  obtain ⟨P',hp⟩ := polynomial_linear D P
  obtain ⟨Q',hq⟩ := polynomial_linear D Q
  obtain ⟨R',hr⟩ := polynomial_linear D R
  have nz' : R' ≠ 0 := by
    intro zero
    apply nz
    apply MvPolynomial.funext
    intro u
    have eq : D (u - t • T u) = u := by
      change (u - t • T u) + t • T (u - t • T u) = u
      rw [map_sub,map_smul,nil,smul_zero,sub_zero,sub_add_cancel]
    simpa only [zero,eq,map_zero] using (hr (u - t • T u)).symm
  have eq : (R' * R) * (P' * Q) = (R' * R) * (Q' * P) := by
    apply MvPolynomial.funext
    intro y
    simp only [map_mul,hp,hq,hr]
    by_cases hy : eval y R = 0
    · rw [hy,mul_zero,zero_mul,zero_mul]
    by_cases hd : eval (D y) R = 0
    · rw [hd,zero_mul,zero_mul,zero_mul]
    rw [hR _ _ hd hy (fixed y t)]
  have r := congrArg (eval x) (mul_left_cancel₀ (mul_ne_zero nz' nz) eq)
  rw [map_mul,map_mul,hp,hq] at r
  exact r

variable {F : Type} [Field F] [Algebra (MvPolynomial U K) F]
  [IsFractionRing (MvPolynomial U K) F]

def FactorsThrough (π : (U → K) → B) (x : F) : Prop :=
  Descends π (num (MvPolynomial U K) x) (den (MvPolynomial U K) x).val

end ThreePlane.Exchange.Realize
