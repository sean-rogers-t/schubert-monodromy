module

public import Schubert.PresentationPairing

@[expose] public section

/-! # Integral duality for the symmetric Grassmannian presentation

Evaluating the complement pairing at the unit selects the rectangle
coefficient. Thus the pairings by formal complements and by integration
of the product agree. This proves integral unimodularity directly in the
quotient and gives its dual basis, without using cohomological duality.
-/

noncomputable section
namespace Schubert.Presentation
open Finset

variable {k m : ℕ} [NeZero k]

theorem pairing_unit (p : Gr k m) : pairing 1 p = integrate k m p := by
  rw [← empty_class k m,pairing_left,dualShape_dual,integrate_eq]

theorem pairing_eq (p q : Gr k m) : pairing p q = integrate k m (p*q) := by
  have h := pairing_shift 1 q p
  rw [one_mul,pairing_unit,mul_comm q] at h
  exact h

/-- Multiplication by the complementary Schur determinant extracts the
chosen integral coefficient by integration. -/
theorem integral_dual (x : Shape k m) (p : Gr k m) :
    integrate k m (p * basisClass k m (dualShape x)) = atShape x p := by
  rw [← pairing_eq,pairing_right,dualShape_dual]

open scoped Classical in
/-- The intersection matrix of the Schur basis is the permutation
matrix of rectangle complementation. -/
theorem integral_schur (x y : Shape k m) :
    integrate k m (basisClass k m x * basisClass k m y) =
      if dualShape x = y then 1 else 0 := by
  rw [← pairing_eq,pairing_left,atShape_basis]

/-- Adjoint of the product followed by integration. -/
def traceMap (k m : ℕ) [NeZero k] : Gr k m →ₗ[ℤ] Module.Dual ℤ (Gr k m) where
  toFun p := {
    toFun q := integrate k m (p*q)
    map_add' q r := by rw [mul_add,map_add]
    map_smul' c q := by rw [mul_smul_comm,map_zsmul]; rfl }
  map_add' p q := by
    apply LinearMap.ext
    intro r
    change integrate k m ((p+q)*r) = integrate k m (p*r) + integrate k m (q*r)
    rw [add_mul,map_add]
  map_smul' c p := by
    apply LinearMap.ext
    intro q
    change integrate k m ((c • p)*q) = c • integrate k m (p*q)
    rw [smul_mul_assoc,map_zsmul]

theorem trace_injective : Function.Injective (traceMap k m) := by
  intro p q h
  apply (schubertBasis k m).repr.injective
  ext x
  rw [coordinate,coordinate,← integral_dual,← integral_dual]
  exact DFunLike.congr_fun h _

theorem trace_surjective : Function.Surjective (traceMap k m) := by
  classical
  let := Fintype.ofFinite (Shape k m)
  intro f
  let p := ∑ x : Shape k m, f (basisClass k m (dualShape x)) • basisClass k m x
  have val (x : Shape k m) : atShape x p = f (basisClass k m (dualShape x)) := by
    simp only [p,map_sum,map_zsmul,atShape_basis]
    simp
  refine ⟨p,(schubertBasis k m).ext fun y => ?_⟩
  have e : schubertBasis k m y = basisClass k m y := basis_apply _
  rw [e]
  change integrate k m (p * basisClass k m y) = f (basisClass k m y)
  rw [← pairing_eq,pairing_right,val,dualShape_dual]

/-- Integral perfect pairing in the presentation. -/
def perfectPairing (k m : ℕ) [NeZero k] : Gr k m ≃ₗ[ℤ] Module.Dual ℤ (Gr k m) :=
  LinearEquiv.ofBijective (traceMap k m) ⟨trace_injective,trace_surjective⟩

theorem perfectPairing_apply (p q : Gr k m) :
    perfectPairing k m p q = integrate k m (p*q) := rfl

end Schubert.Presentation
