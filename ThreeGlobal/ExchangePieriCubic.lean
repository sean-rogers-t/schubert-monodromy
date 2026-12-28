module

public import ThreeGlobal.ExchangePieriFour
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Coupling the four distinguished labels

The two quotient maps have kernel directions with slopes z and z².
Thus the effect of moving one coordinate plane towards the other
is a general cubic in z. Four different labels give an invertible
Vandermonde matrix. The proof is over the coefficient field and the
right-hand sides may be polynomials with zero constant term.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double

open ThreePlane.Frame ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m}

def slope (K : Type) [Field K] (b : Bool) (i : ι) : K :=
  let u : K := (Fintype.equivFin ι i).val
  if b then u^2 else u

theorem distinct (K : Type) [Field K] [CharZero K] (b : Bool) :
    Function.Injective (slope (ι := ι) K b) := by
  intro i j eq
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  cases b
  · exact Nat.cast_injective eq
  simp only [slope, ite_true,← Nat.cast_pow] at eq
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (Nat.cast_injective eq)

private theorem cubic [CharZero K] (T : Finset ι) (size : T.card = 4)
    (y : ι → R K ι n) (hy : ∀ i, constantCoeff (y i) = 0) :
    ∃ g : Fin 4 → R K ι n, (∀ i, constantCoeff (g i) = 0) ∧
      ∀ i ∈ T, let z := C (slope K false i); g 0 + z * g 1 + z^2 * g 2 + z^3 * g 3 = y i := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card T = 4 by simp [size])).symm
  let u := fun j => slope K false (e j).val
  have inj : Function.Injective u :=
    (distinct K false).comp (Subtype.val_injective.comp e.injective)
  let M := vandermonde u
  have unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact det_vandermonde_ne_zero_iff.mpr inj
  obtain ⟨N,hN⟩ : ∃ N : Mat K 4, M * N = 1 := ⟨↑unit.unit⁻¹,unit.unit.mul_inv⟩
  let v := fun j => y (e j).val
  let g := (N.map C) *ᵥ v
  have eq : (M.map C) *ᵥ g = v := by
    rw [show g = (N.map C) *ᵥ v from rfl,Matrix.mulVec_mulVec,← Matrix.map_mul,hN]
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
  refine ⟨g,fun i => ?_,fun i hi => ?_⟩
  · simp [g,mulVec,dotProduct,v,hy]
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have w := congrFun eq j
  simp only [mulVec,dotProduct,Fin.sum_univ_four,Matrix.map_apply,M,vandermonde_apply,
    u,v,hj,Fin.val_zero,Fin.val_one,map_pow,pow_zero,pow_one,one_mul] at w
  exact w

namespace Four
variable (t : Four s)

theorem cross [CharZero K] (b : Bool) (y : ι → R K ι n) (hy : ∀ i, constantCoeff (y i) = 0) :
    ∃ U V P Q : R K ι n, constantCoeff U = 0 ∧ constantCoeff V = 0 ∧
      constantCoeff P = 0 ∧ constantCoeff Q = 0 ∧ ∀ i ∈ t.labels,
      U - C (slope K (!b) i) * V +
        C (slope K b i) * (P - C (slope K (!b) i) * Q) = y i := by
  obtain ⟨g,hg,eq⟩ := cubic t.labels t.size y hy
  cases b
  · refine ⟨g 0,-g 2,g 1,-g 3,hg 0,by simp [hg],hg 1,by simp [hg],fun i hi => ?_⟩
    rw [← eq i hi]
    simp only [slope,Bool.not_false, ite_true, Bool.false_eq_true, ite_false,map_pow]
    ring
  refine ⟨g 0,-g 1,g 2,-g 3,hg 0,by simp [hg],hg 2,by simp [hg],fun i hi => ?_⟩
  rw [← eq i hi]
  simp only [slope,Bool.not_true, ite_true,Bool.false_eq_true,ite_false,map_pow]
  ring

end Four
end ThreePlane.Compute.Pieri.Double
