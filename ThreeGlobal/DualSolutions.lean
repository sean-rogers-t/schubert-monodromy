module

public import ThreeGlobal.DualPairing
public import ThreeGlobal.DualPartition
public import ThreeGlobal.DualTransport

/-!
# Annihilator duality for arbitrary Schubert conditions

Duality is defined on the actual subspaces. Reversing the dual coordinates
makes the flag convention compatible with lower unitriangular matrices.
The rank comparison does not require an enumerative dimension count.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Duality

open Module ThreePlane.Frame

variable {L ι : Type*} [Field L] {n k m : ℕ}
    {g h : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ}

/-- The two frames are dual after reversing the coordinate order. -/
def Paired (g h : ι → Frame L (Fin n)) : Prop :=
  ∀ i j l, (∑ r, g i j r * h i l r.rev) = if j = l.rev then 1 else 0

theorem ann_conjugate {F : Type*} [Field F] [Algebra F L]
    (σ : L ≃ₐ[F] L) (P : Submodule L (Fin n → L)) :
    ann (conjugatePlane σ P) = conjugatePlane σ (ann P) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    apply mem_ann.mpr
    rintro _ ⟨x, hx, rfl⟩
    change (∑ j, σ (x j) * σ (y j.rev)) = 0
    simpa only [map_sum, map_mul, map_zero] using congrArg σ (mem_ann.mp hy x hx)
  · rw [conjugatePlane_finrank, finrank_ann, finrank_ann, conjugatePlane_finrank]

/-- Schubert inequalities for every step, in both directions. Empty rows
and columns are allowed. No open-cell or exact-rank assumption is used. -/
theorem solution_iff (hg : Paired g h) (hn : n = k + m)
    (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m)
    (H : Submodule L (Fin n → L)) :
    Solution g a m H ↔ Solution h (fun i => transpose m (a i)) k (ann H) := by
  have dim := finrank_ann_add H
  by_cases hd : finrank L H = k
  · have hd' : finrank L (ann H) = m := by omega
    unfold Solution
    rw [and_iff_right hd, and_iff_right hd']
    refine forall_congr' fun i => rank_iff hn (ha i) (hb i)
      ((intersectionRank_mono H (flag_mono (g i))).monotoneOn _)
      ((intersectionRank_mono (ann H) (flag_mono (h i))).monotoneOn _) ?_
    intro t ht
    unfold intersectionRank
    rw [flag_eq_ann (hg i) ht]
    have d := finrank_ann_inf_ann H (flag (g i) t)
    rw [flag_dim, min_eq_left ht] at d
    omega
  · have hd' : finrank L (ann H) ≠ m := by omega
    simp only [Solution, hd, hd', false_and]

/-- The full solution sets are in bijection, even for special flags. -/
def dualPlanes (hg : Paired g h) (hn : n = k + m)
    (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    ↥(solutions g a m) ≃ ↥(solutions h (fun i => transpose m (a i)) k) where
  toFun P := ⟨ann P.val, (solution_iff hg hn ha hb _).mp P.property⟩
  invFun Q := ⟨ann Q.val, (solution_iff hg hn ha hb _).mpr (by
    rw [ann_ann]
    exact Q.property)⟩
  left_inv P := Subtype.ext (ann_ann P.val)
  right_inv Q := Subtype.ext (ann_ann Q.val)

end ThreePlane.Duality
