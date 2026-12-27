module

public import ThreeGlobal.RealizeRational
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Independence of square classes from separated intervals

A square in the rational function field which is a polynomial is
already a polynomial square. The coprime factors of a polynomial
square over an algebraically closed field are themselves squares.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial IsFractionRing Finset

variable {R F K U I ι κ : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F] [Field K]

theorem square_of_fraction {x : R} (h : IsSquare (algebraMap R F x)) : IsSquare x := by
  obtain ⟨v,eq⟩ := h.exists_sq
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective R v
  have nz : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have dn : algebraMap R F q ≠ 0 := by
    rw [← map_zero (algebraMap R F)]
    exact (IsFractionRing.injective R F).ne nz
  have cross : x * q^2 = p^2 := by
    apply IsFractionRing.injective R F
    rw [map_mul,map_pow,map_pow,eq,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ dn)]
  exact IsSquare.of_mul_right (pow_ne_zero 2 nz) ((isSquare_iff_exists_sq _).mpr ⟨p,cross⟩)
    ((isSquare_iff_exists_sq _).mpr ⟨q,rfl⟩)

theorem denominator_ne (x : F) :
    algebraMap R F (den R x) ≠ 0 := by
  rw [← map_zero (algebraMap R F)]
  exact (IsFractionRing.injective R F).ne (nonZeroDivisors.ne_zero (den R x).property)

def supportPoly (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R F] [IsFractionRing R F] (x : F) : R := num R x * (den R x).val

theorem support_eq (x : F) :
    algebraMap R F (supportPoly R x) = x * algebraMap R F (den R x)^2 := by
  rw [supportPoly,map_mul,sq,← mul_assoc]
  congr 1
  exact (div_eq_iff (denominator_ne x)).mp (mk'_num_den' R x)

theorem support_ne {x : F} (ne : x ≠ 0) : supportPoly R x ≠ 0 :=
  mul_ne_zero (fun h => ne (eq_zero_of_num_eq_zero h))
    (nonZeroDivisors.ne_zero (den R x).property)

theorem square_of_support {x : F} (h : IsSquare (supportPoly R x)) : IsSquare x := by
  obtain ⟨p,eq⟩ := (h.map (algebraMap R F)).exists_sq
  rw [support_eq] at eq
  exact (isSquare_iff_exists_sq _).mpr ⟨p / algebraMap R F (den R x),by
    rw [div_pow,← eq,mul_div_cancel_right₀ _ (pow_ne_zero 2 (denominator_ne x))]⟩

variable [IsAlgClosed K]

theorem square_of_coprime {x y : MvPolynomial U K} (cop : IsRelPrime x y)
    (h : IsSquare (x*y)) : IsSquare x := by
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial U K)
  obtain ⟨p,hp⟩ := h.exists_sq
  have unit := cop (gcd_dvd_left x y) (gcd_dvd_right x y)
  obtain ⟨z,v,hv⟩ := exists_associated_pow_of_mul_eq_pow unit hp
  obtain ⟨k,_,hk⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq k (n := 2) (by decide)
  exact (isSquare_iff_exists_sq _).mpr ⟨z*C a,by rw [← hv,hk,mul_pow,← map_pow,ha]⟩

theorem square_of_product [Fintype I] {v : I → MvPolynomial U K}
    (cop : ∀ i j, i ≠ j → IsRelPrime (v i) (v j))
    (h : IsSquare (∏ i, v i)) (i : I) : IsSquare (v i) := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i)] at h
  exact square_of_coprime (IsRelPrime.prod_right fun j hj =>
    cop i j (mem_erase.mp hj).1.symm) h

end ThreePlane.Exchange.Realize
