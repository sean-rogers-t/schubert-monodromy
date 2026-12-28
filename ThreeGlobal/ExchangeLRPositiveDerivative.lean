module

public import ThreeGlobal.ExchangeLRPositiveMaximum
public import ThreeGlobal.ExchangeLRTangentInverse
public import ThreeGlobal.ExchangeLRTangentRecover
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extremal upper echelon solutions

The Euclidean norm of the free entries observes only the plane. The
auxiliary representing matrices are uniquely determined by the plane.
Surjectivity of the differential follows from independent flag entries.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Positive

open Module Diag Tangent

variable {ι : Type} {n k : ℕ} {p : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {F : ι → Mat n n} {w : Vars .upper p R}

def euclid (p : Fin k → Fin n) :
    (Slot .upper p → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Slot .upper p) :=
  (EuclideanSpace.equiv _ ℂ).symm

def objective (p : Fin k → Fin n) (X : Mat n k) : ℝ :=
  ‖euclid p (read .upper p X)‖

theorem continuous_objective (p : Fin k → Fin n) : Continuous (objective p) := by
  have c : Continuous (read .upper p) :=
    continuous_pi fun u => continuous_id.matrix_elem u.2.val u.1
  exact ((euclid p).continuous.comp c).norm

theorem determined (hp : StrictMono p) (hr : ∀ i, StrictMono (R i))
    (hu : ∀ i, IsUnit (F i).det) (sol : equations F w = 0) :
    recover .upper p R F (point w) = w := by
  have hx : Tangent.Normal .upper p (point w) := normal_fill _ hp.injective _
  have hz (i : ι) : Upper (R i) (witness w i) := normal_fill .upper (hr i).injective _
  have z := (residual_zero F (point w) w).mp sol
  rw [recover_eq .upper hu hx.chart hz z]
  exact Prod.ext (read_fill ..) (Prod.ext rfl (funext fun _ => read_fill ..))

variable [Fintype ι]

private theorem smooth (F : ι → Mat n n) :
    ContDiff ℂ 1 (equations (b := .upper) (P := p) (R := R) F) :=
  smooth_residual F contDiff_id fun i j => smooth_fill contDiff_fst i j

private theorem onto (hp : StrictMono p) (hr : ∀ i, StrictMono (R i))
    (hf : Free F) (sol : equations F w = 0) :
    Function.Surjective (fderiv ℂ (equations F) w) := by
  have hx : Tangent.Normal .upper p (point w) := normal_fill _ hp.injective _
  have hz (i : ι) : Upper (R i) (witness w i) := normal_fill .upper (hr i).injective _
  have z := (residual_zero F (point w) w).mp sol
  intro Y
  obtain ⟨v,hv⟩ := Tangent.surjective hf hx hz z (fun i => Matrix.of (Y i))
  have d := ((smooth F).differentiable one_ne_zero w).hasFDerivAt
  have eq := (d.comp_hasDerivAt_of_eq 0 (Chart.line_deriv w v) (by simp)).unique (along F w v)
  refine ⟨v,eq.trans ?_⟩
  funext i r j
  exact congrArg (fun a => a i r j) hv

theorem extremal (hp : StrictMono p) (hr : ∀ i, StrictMono (R i))
    (hf : Free F) (hu : ∀ i, IsUnit (F i).det) (sol : equations F w = 0)
    (max : ∀ v : Vars .upper p R, equations F v = 0 →
      objective p (point v) ≤ objective p (point w)) :
    dim .upper p = ∑ i, codim (R i) := by
  let obs : Vars .upper p R →L[ℂ] EuclideanSpace ℂ (Slot .upper p) :=
    (euclid p).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ _ _)
  have obj (v : Vars .upper p R) : objective p (point v) = ‖obs v‖ := by
    rw [objective,point,read_fill]
    rfl
  have smoothAt : ContDiffAt ℂ 1 (equations F) w := (smooth F).contDiffAt
  have sq : finrank ℂ (Vars .upper p R) = finrank ℂ (Out ι n k) := by
    refine square_at_maximum smoothAt (smoothAt.differentiableAt one_ne_zero).hasFDerivAt
      (onto hp hr hf sol) obs (fun v h => ?_) (fun v h e => ?_)
    · rw [← obj,← obj]
      exact max v (h.trans sol)
    have same : point v = point w := congrArg (fill .upper p) ((euclid p).injective e)
    exact (determined hp hr hu (h.trans sol)).symm.trans
      ((congrArg (recover .upper p R F) same).trans (determined hp hr hu sol))
  have w' : finrank ℂ (ι → Mat n k) = finrank ℂ (Out ι n k) := by
    simp only [Out,finrank_pi,finrank_pi_fintype,finrank_matrix,finrank_self,
      Fintype.card_fin,mul_one,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have e := dimensions .upper hp hr
  omega

end ThreePlane.Compute.LR.Positive
