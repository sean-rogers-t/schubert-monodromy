module

public import ThreeGlobal.ExchangeExtremes
public import ThreeGlobal.ExchangeMotionSolve

/-!
# Zero Euler pairings for arbitrary balanced packets

The ambient arrows are independent. Restricting the incidence velocity at
one packet gives a mixed inequality. Moving both packets gives the opposite
bound on the intersection/exterior diagonal. No flag ranks are required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}


structure Balanced (ar : ι → Arrows n L) (H : Packet ι n L) : Prop where
  keep : preserved ar H
  zero : euler (rk H) (dims ι n - rk H) = 0

def joint (H P : Packet ι n L) : System ι n L :=
  fun u v => stable (H u) (H v) ⊓ stable (P u) (P v)

omit [Fintype ι] in
theorem joint_corank (H P : Packet ι n L) (u v : ArmVertex ι n) :
    coRank (joint H P) u v =
      rk H u * (dims ι n - rk H) v + rk P u * (dims ι n - rk P) v -
      rk (H ⊓ P) u * (dims ι n - rk (H ⊔ P)) v := by
  rw [coRank,joint,stable_inf_rank]
  simp only [rk, dims, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply]
  ring

theorem joint_excess (H P : Packet ι n L) :
    excess (joint H P) = euler (rk H) (dims ι n - rk H) +
      euler (rk P) (dims ι n - rk P) -
      euler (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) := by
  simp only [excess, joint_corank, euler, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

variable {K : Type} [Field K] [Algebra K L] [CharZero K]


theorem solves_mixed (hi : AlgebraicIndependent K (entries ar)) (hh : preserved ar H)
    {I J : Packet ι n L} (il : I ≤ H) (jl : H ≤ J) : Solves ar ⊥ I J ⊤ := by
  intro N _ _
  obtain ⟨X,hx⟩ := pair_motion hi hh hh N
  refine ⟨X,?_,fun _ _ _ => Submodule.mem_top,fun b x h => jl _ ((hx b).1 x (il _ h))⟩
  intro v x h
  change x = 0 at h
  rw [h, Matrix.mulVec_zero]
  exact Submodule.zero_mem _

theorem mixed (hi : AlgebraicIndependent K (entries ar)) (hh : preserved ar H)
    {I J : Packet ι n L} (hI : preserved ar I) (hJ : preserved ar J) (il : I ≤ H)
    (jl : H ≤ J) : 0 ≤ euler (rk I) (dims ι n - rk J) := by
  simpa only [rk_bot, rk_top, sub_zero] using
    euler_nonneg_of_solve (bot_preserved ar) hI hJ (top_preserved ar) bot_le le_top
      (solves_mixed hi hh il jl)

theorem nonneg (hi : AlgebraicIndependent K (entries ar)) (hh : preserved ar H) :
    0 ≤ euler (rk H) (dims ι n - rk H) :=
  mixed hi hh hh hh le_rfl le_rfl

theorem Balanced.rigid (b : Balanced ar H) (hi : AlgebraicIndependent K (entries ar)) :
    HomZero ar ⊥ H H ⊤ := by
  apply homZero_of_solve (bot_preserved ar) b.keep b.keep (top_preserved ar) bot_le le_top
    (solves_mixed hi b.keep le_rfl le_rfl)
  simpa only [rk_bot, rk_top, sub_zero] using b.zero

theorem pair_zero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) : euler (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) = 0 := by
  have he : 0 ≤ excess (joint H P) := by
    apply excess_nonneg _ ar _ (pair_motion hi h.keep p.keep)
    intro X hx b
    exact ⟨preserves_change h.keep h.keep X (fun t => (hx t).1) b,
      preserves_change p.keep p.keep X (fun t => (hx t).2) b⟩
  rw [joint_excess,h.zero,p.zero] at he
  have := mixed hi h.keep (h.keep.inf p.keep) (h.keep.sup p.keep) inf_le_left le_sup_left
  omega

end ThreePlane.Exchange
