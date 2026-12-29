module

public import ThreeGlobal.ExchangeComplexityEntrance
public import ThreeGlobal.ExchangeComplexityForecast

/-!
# The public routes on a family of unsimplified inputs

The dispatch identity holds for an arbitrary general-rank solver.
Each charge is exactly the charge of the original shape in label order.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Entrance

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension Complexity

variable {k m B : ℕ}

theorem dispatch (core : ℕ → ℕ → Partitions → Answer) (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Score.dispatch core k m (raw k m B) = core k m (raw k m B) := by
  simp [Score.dispatch,show k ≠ 2 by omega,show m ≠ 2 by omega,Score.basic,
    small_none hk hm,trimmed,Simplify.accelerate,probe_none hk hm,accelerate,
    show k ≠ 0 by omega,show m ≠ 0 by omega,peel_none hk hm,Simplify.run,
    (validate_iff_validInput ..).mpr (valid hk hm),Simplify.loop,step_stop hk hm,
    Score.terminal,opposite_none hk hm,Score.orient,show ¬m < k by omega]

theorem packed (kernel : Packed.Kernel) (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Packed.algorithm kernel k m (raw k m B) = Packed.solve kernel (shape hk hm) (Equiv.refl _) := by
  rw [Packed.algorithm,dispatch _ hk hm,Packed.fromPartitions]
  split
  next h => rw [(validate_iff_validInput ..).mpr (valid hk hm)] at h; contradiction
  rfl

theorem solve (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Joint.solve k m (raw k m B) =
      Packed.solve (Joint.kernel (Joint.choose k m (raw k m B).length)) (shape hk hm)
        (Equiv.refl _) := by
  rw [Joint.solve_packed,packed _ hk hm]

theorem adaptive (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Adaptive.total k m (raw k m B) = Adaptive.charge (shape hk hm) (Equiv.refl _) := by
  simp [Adaptive.total,Adaptive.countJobs,jobs hk hm,Adaptive.priceOf,
    (validate_iff_validInput ..).mpr (valid hk hm),show k ≠ 2 by omega,show m ≠ 2 by omega,
    row_none hk hm,opposite_none hk hm,show ¬m < k by omega,Adaptive.dp]
  split
  next h => rw [(validate_iff_validInput ..).mpr (valid hk hm)] at h; contradiction
  rfl

theorem total (route : Joint.Route) (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Joint.total route k m (raw k m B) = Joint.charge route (shape hk hm) (Equiv.refl _) := by
  simp [Joint.total,Joint.countJobs,jobs hk hm,Joint.priceOf,
    (validate_iff_validInput ..).mpr (valid hk hm),show k ≠ 2 by omega,show m ≠ 2 by omega,
    row_none hk hm,opposite_none hk hm,show ¬m < k by omega,Joint.dp]
  split
  next h => rw [(validate_iff_validInput ..).mpr (valid hk hm)] at h; contradiction
  rfl

theorem spent (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Joint.spent k m (raw k m B) =
      Joint.charge (Joint.choose k m (raw k m B).length) (shape hk hm) (Equiv.refl _) :=
  total _ hk hm

end ThreePlane.Compute.LR.Entrance
