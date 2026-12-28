module

public import ThreeGlobal.ExchangeLRTangentLinear
public import ThreeGlobal.ExchangeLRDiagMatrix

/-!
# Recovering the auxiliary matrices

For a pivot-normalized representative X, the equations determine Z by
normalizing the columns of the inverse flag matrix applied to X.
Reading the pivot rows of F Z then recovers W. This works on a
neighborhood of every solution where the indicated minors are nonzero.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {F : ι → Mat n n} {X : Mat n k} {W : ι → Mat k k} {Z : ι → Mat n k}

def basis (R : ι → Fin k → Fin n) (F : ι → Mat n n) (X : Mat n k) (i : ι) :=
  normAt (R i) ((F i)⁻¹ * X)

def multiplier (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (F : ι → Mat n n)
    (X : Mat n k) (i : ι) := (F i * basis R F X i).submatrix P id

def recover (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (F : ι → Mat n n)
    (X : Mat n k) := record b P R X (multiplier P R F X) (basis R F X)

theorem recovery (hu : ∀ i, IsUnit (F i).det) (hx : Diag.Chart P X)
    (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) :
    (∀ i, minor (R i) ((F i)⁻¹ * X) ≠ 0) ∧ basis R F X = Z ∧ multiplier P R F X = W := by
  have z (i : ι) : (F i)⁻¹ * X * W i = Z i := by
    rw [Matrix.mul_assoc,sol i,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (hu i),Matrix.one_mul]
  have nz (i) : minor (R i) ((F i)⁻¹ * X) * (W i).det ≠ 0 := by
    rw [← minor_mul,z]
    exact (hz i).1.nz
  have eq : basis R F X = Z := by
    funext i
    have m := left_ne_zero_of_mul (nz i)
    refine (normAt_chart m).unique (hz i).1 ?_
    rw [normAt_cols m,← z i,cols_mul_unit _ (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (nz i)))]
  refine ⟨fun i => left_ne_zero_of_mul (nz i),eq,?_⟩
  funext i
  rw [multiplier,eq,← sol i,Diag.submatrix_mul,show X.submatrix P id = 1 from hx,Matrix.one_mul]

theorem recover_eq (b : Mode) (hu : ∀ i, IsUnit (F i).det) (hx : Diag.Chart P X)
    (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) :
    recover b P R F X = record b P R X W Z := by
  obtain ⟨_,z,w⟩ := recovery hu hx hz sol
  rw [recover,z,w]

theorem continuousAt_recover (b : Mode) (hu : ∀ i, IsUnit (F i).det) (hx : Diag.Chart P X)
    (fit : Fits R F X) : ContinuousAt (recover b P R F) X := by
  obtain ⟨W,Z,hz,sol⟩ := fit
  have nz := (recovery hu hx hz sol).1
  have cb (i) : ContinuousAt (fun U => basis R F U i) X :=
    (continuousAt_normAt (nz i)).comp
      (f := fun U : Mat n k => (F i)⁻¹ * U)
      (continuous_const.matrix_mul continuous_id).continuousAt
  have cm (i) : ContinuousAt (fun U => multiplier P R F U i) X := by
    have t : Continuous (fun V : Mat n k => (F i * V).submatrix P id) :=
      (continuous_const.matrix_mul continuous_id).matrix_submatrix P id
    exact t.continuousAt.comp (cb i)
  have f (i) : Continuous (fun V : Mat n k => read .upper (R i) V) :=
    continuous_pi fun u => continuous_id.matrix_elem u.2.val u.1
  have g : Continuous (fun V : Mat n k => read b P V) :=
    continuous_pi fun u => continuous_id.matrix_elem u.2.val u.1
  refine g.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_)
  · exact continuousAt_pi.mpr fun i => (show Continuous
      (fun M : Mat k k => fun r j => M r j) from
        continuous_pi fun r => continuous_pi fun j => continuous_id.matrix_elem r j).continuousAt.comp
      (cm i)
  exact continuousAt_pi.mpr fun i => (f i).continuousAt.comp (cb i)

end ThreePlane.Compute.LR.Tangent
