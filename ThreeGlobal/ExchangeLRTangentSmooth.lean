module

public import ThreeGlobal.ExchangeLRTangentMix
public import ThreeGlobal.ExchangeLRBranchInverse

/-! Smoothness of the two systems in the common parameter and the free entries. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι κ : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {S : κ → Fin k → Fin n} {b : Mode}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem smooth_fill {v : E → Slot b P → ℂ} (hv : ContDiff ℂ 1 v) (i j) :
    ContDiff ℂ 1 (fun z => fill b P (v z) i j) := by
  by_cases h : i ∈ rows b P j
  · simp only [fill_apply,dite_eq_left h]
    exact contDiff_pi.mp hv ⟨j,i,h⟩
  simp only [fill_apply,dite_eq_right h]
  exact contDiff_const

variable [Fintype ι]

theorem smooth_residual (F : ι → Mat n n) {v : E → Vars b P R} (hv : ContDiff ℂ 1 v)
    {M : E → Mat n k} (hM : ∀ i j, ContDiff ℂ 1 (fun z => M z i j)) :
    ContDiff ℂ 1 (fun z => residual F (M z) (v z)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun r => contDiff_pi.mpr fun j => ?_
  have hf (u : Fin k) : ContDiff ℂ 1 (fun z => factor (v z) i u j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hv.snd.fst i) u) j
  have hz (u : Fin n) : ContDiff ℂ 1 (fun z => witness (v z) i u j) :=
    smooth_fill (contDiff_pi.mp hv.snd.snd i) u j
  simp only [residual,Matrix.sub_apply,Matrix.mul_apply]
  exact (ContDiff.sum fun a _ => (hM r a).mul (hf a)).sub
    (ContDiff.sum fun a _ => contDiff_const.mul (hz a))

variable [Fintype κ]

theorem smooth_left (i j) :
    ContDiff ℂ 1 (fun z : ℂ × Pair P R S => left z.1 z.2 i j) := by
  by_cases h : P j < i
  · simp only [left,Matrix.of_apply,ite_eq_left h]
    exact (contDiff_fst.pow _).mul (smooth_fill contDiff_snd.snd.fst i j)
  simp only [left,Matrix.of_apply,ite_eq_right h]
  exact smooth_fill contDiff_snd.fst.fst i j

theorem smooth_right (i j) :
    ContDiff ℂ 1 (fun z : ℂ × Pair P R S => right z.1 z.2 i j) := by
  by_cases h : i < P j
  · simp only [right,Matrix.of_apply,ite_eq_left h]
    exact (contDiff_fst.pow _).mul (smooth_fill contDiff_snd.fst.fst i j)
  simp only [right,Matrix.of_apply,ite_eq_right h]
  exact smooth_fill contDiff_snd.snd.fst i j

theorem continuous_left :
    Continuous (fun z : ℂ × Pair P R S => left z.1 z.2) :=
  continuous_matrix fun i j => (smooth_left i j).continuous

theorem continuous_right :
    Continuous (fun z : ℂ × Pair P R S => right z.1 z.2) :=
  continuous_matrix fun i j => (smooth_right i j).continuous

def system (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (S : κ → Fin k → Fin n)
    (F : ι → Mat n n) (G : κ → Mat n n) (z : ℂ × Pair P R S) : Out ι n k × Out κ n k :=
  (residual F (left z.1 z.2) z.2.1, residual G (right z.1 z.2) z.2.2)

theorem smooth_system (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (S : κ → Fin k → Fin n)
    (F : ι → Mat n n) (G : κ → Mat n n) :
    ContDiff ℂ 1 (system P R S F G) :=
  (smooth_residual F contDiff_snd.fst smooth_left).prodMk
    (smooth_residual G contDiff_snd.snd smooth_right)

end ThreePlane.Compute.LR.Tangent
