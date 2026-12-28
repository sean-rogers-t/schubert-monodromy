module

public import ThreeGlobal.ExchangeScalar
public import ThreeGlobal.ExchangeDistinct
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Count the distinct values of any term after scalar projection. -/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Code QF

variable {T σ E : Type} [DecidableEq T] [Field E] [IsAlgClosed E] [CharZero E]

def countLine (y : σ → Uni T) (p : QF T σ) : ℕ :=
  sieve y p rootCount (envelope y p)

theorem countLine_eq [Algebra (Base T) E] (y : σ → Uni T) (p : QF T σ)
    (fin : (locus E y p).Finite) : countLine y p = (locus E y p).ncard := by
  have all : Measures (T := T) rootCount (Set.univ : Set E) := by
    intro h nz
    rw [Set.inter_univ,← Nat.card_coe_set_eq]
    exact rootCount_eq E h nz
  have m := sieve_iff y p (roots_finite E) all (envelope y p) (envelope_ne y p)
  have incl := envelope_covers y p fin (roots_finite E _ (envelope_ne y p))
  rw [Set.inter_univ,Set.inter_eq_self_of_subset_right incl] at m
  exact m

variable [Fintype σ] [Encodable σ] [DecidableEq σ]

def countValues (l : Term T σ) (p : QF T σ) : ℕ :=
  countLine line (eliminate l p)

theorem countValues_algebra [Algebra (Base T) E] (l : Term T σ) (p : QF T σ)
    (fin : {w | Holds (algebraMap (Base T) E ∘ params) w p}.Finite) :
    countValues l p = ((fun y => l.eval (algebraMap (Base T) E ∘ params) y) ''
      {w | Holds (algebraMap (Base T) E ∘ params) w p}).ncard := by
  rw [← image,countValues]
  apply countLine_eq
  rw [image]
  exact fin.image _

theorem countValues_eq (x : T → E) (hx : AlgebraicIndependent ℤ x) (l : Term T σ)
    (p : QF T σ) (fin : {w | Holds x w p}.Finite) :
    countValues l p = ((fun y => l.eval x y) '' {w | Holds x w p}).ncard := by
  let j : Base T →+* E := IsFractionRing.lift
    (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hx
  let : Algebra (Base T) E := j.toAlgebra
  have e : algebraMap (Base T) E ∘ params = x := by
    funext i
    change j (algebraMap (MvPolynomial T ℤ) (Base T) (MvPolynomial.X i)) = x i
    exact (IsFractionRing.lift_algebraMap (K := Base T)
      (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hx _).trans (MvPolynomial.aeval_X x i)
  rw [← e] at fin ⊢
  exact countValues_algebra l p fin

end ThreePlane.Compute.Scalar
