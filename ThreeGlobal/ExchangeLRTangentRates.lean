module

public import ThreeGlobal.ExchangeLRTangentSystem
public import ThreeGlobal.ExchangeLRBranchInverse

/-! Directional derivatives in the free coordinates of an echelon chart. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι : Type} {n k l : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {b : Mode}

private theorem product_line (A U : Mat n k) (B V : Mat k l) (r j) :
    HasDerivAt (fun t : ℂ => ((A + t • U) * (B + t • V)) r j)
      ((U * B + A * V) r j) 0 := by
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib,Matrix.smul_apply]
  apply HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i (t : ℂ) => (A r i + t • U r i) * (B i j + t • V i j))
    (A' := fun i => U r i * B i j + A r i * V i j)
  intro i _
  refine ((Chart.line_deriv (A r i) (U r i)).mul
    (Chart.line_deriv (B i j) (V i j))).congr_deriv ?_
  simp only [zero_smul,add_zero]

private theorem constant_line (A : Mat n k) (B V : Mat k l) (r j) :
    HasDerivAt (fun t : ℂ => (A * (B + t • V)) r j) ((A * V) r j) 0 := by
  simpa only [smul_zero,add_zero,Matrix.zero_mul,zero_add] using product_line A 0 B V r j

theorem fill_line (u v : Slot b P → ℂ) (t : ℂ) :
    fill b P (u + t • v) = fill b P u + t • put b P v := by
  rw [fill,fill,map_add,map_smul,add_assoc]

def rate (F : ι → Mat n n) (u v : Vars b P R) : Out ι n k :=
  fun i r j => delta b P R F (point u) (factor u) v i r j

theorem rate_zero {F : ι → Mat n n} {u : Vars b P R}
    (h : Rigid b P R F (point u) (factor u)) (v : Vars b P R) (hv : rate F u v = 0) :
    v = 0 := by
  apply h.kernel v
  funext i
  ext r j
  exact congrArg (fun z => z i r j) hv

theorem along (F : ι → Mat n n) (u v : Vars b P R) :
    HasDerivAt (fun t : ℂ => equations F (u + t • v)) (rate F u v) 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun r => hasDerivAt_pi.mpr fun j => ?_
  have hx (t : ℂ) : point (u + t • v) = point u + t • put b P v.1 :=
    fill_line _ _ t
  have hz (t : ℂ) :
      witness (u + t • v) i = witness u i + t • put .upper (R i) (v.2.2 i) :=
    fill_line _ _ t
  have hw (t : ℂ) : factor (u + t • v) i = factor u i + t • factor v i := rfl
  simp only [equations,residual,hx,hz,hw,Matrix.sub_apply]
  exact (product_line (point u) (put b P v.1) (factor u i) (factor v i) r j).sub
    (constant_line (F i) (witness u i) (put .upper (R i) (v.2.2 i)) r j)

end ThreePlane.Compute.LR.Tangent
