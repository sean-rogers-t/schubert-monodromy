module

public import ThreeGlobal.ExchangeGeneric
import all ThreeGlobal.ExchangeMotionSolve

/-!
# Two relative differentials inside and above a balanced packet

Move the balanced packet and an intermediate packet simultaneously.
Rigidity forces the velocity to preserve the balanced one. The
prescribed motion then solves a differential between the indicated
subobject and quotient, on either side of the balanced packet.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}
variable {K : Type} [Field K] [Algebra K L] [CharZero K] [Fintype ι]
    {ar : ι → Arrows n L} {H I D J : Packet ι n L}

private theorem between (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (d : preserved ar D) (a : I ≤ D) (b : D ≤ J) (N : Motions ι n L)
    (hn : ∀ e, N e ∈ stable ((H ⊓ I) (armSource e)) ((H ⊔ J) (armTarget e))) :
    ∃ X : Changes ι n L, (∀ v, X v ∈ stable (H v) (H v)) ∧
      ∀ e, N e - deltaAt ar X e ∈ stable (I (armSource e)) (J (armTarget e)) := by
  have split (e) : ∃ M ∈ stable (H (armSource e)) (H (armTarget e)),
      N e - M ∈ stable (I (armSource e)) (J (armTarget e)) := by
    have he := hn e
    rw [Pi.inf_apply,Pi.sup_apply,← stable_sup] at he
    obtain ⟨P,p,Q,q,eq⟩ := Submodule.mem_sup.mp he
    exact ⟨P,p,by rw [← eq,add_sub_cancel_left]; exact q⟩
  choose M hm he using split
  obtain ⟨X,g⟩ := pair_motion hi h.keep d M
  refine ⟨X,rigid_change (h.rigid hi) X (fun e => ?_),fun e => ?_⟩
  · simpa only [sub_sub_cancel] using (stable (H (armSource e)) (H (armTarget e))).sub_mem (hm e) (g e).1
  have lift : M e - deltaAt ar X e ∈ stable (I (armSource e)) (J (armTarget e)) :=
    fun x hx => b _ ((g e).2 x (a _ hx))
  simpa only [sub_add_sub_cancel] using (stable _ _).add_mem (he e) lift

theorem solve_below (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (d : preserved ar D) (a : I ≤ D) (b : D ≤ J) (c : J ≤ H) :
    Solves ar ⊥ I J H := by
  intro N _ hN
  obtain ⟨X,hx,e⟩ := between hi h d a b N (by
    rw [inf_eq_right.mpr (a.trans (b.trans c)),sup_eq_left.mpr c]
    exact hN)
  refine ⟨X,?_,fun v x u => hx v x (c _ (b _ (a _ u))),e⟩
  intro v x u
  rw [show x = 0 from u,mulVec_zero]
  exact (J v).zero_mem

theorem solve_above (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (d : preserved ar D) (a : I ≤ D) (b : D ≤ J) (c : H ≤ I) :
    Solves ar H I J ⊤ := by
  intro N hN _
  obtain ⟨X,hx,e⟩ := between hi h d a b N (by
    rw [inf_eq_left.mpr c,sup_eq_right.mpr (c.trans (a.trans b))]
    exact hN)
  exact ⟨X,fun v x u => b _ (a _ (c _ (hx v x u))),fun _ _ _ => Submodule.mem_top,e⟩

theorem lower_bound (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (d : preserved ar D) (i : preserved ar I) (j : preserved ar J)
    (a : I ≤ D) (b : D ≤ J) (c : J ≤ H) :
    0 ≤ euler (rk I) (rk H - rk J) := by
  simpa only [rk_bot,sub_zero] using euler_nonneg_of_solve
    (bot_preserved ar) i j h.keep bot_le c (solve_below hi h d a b c)

theorem upper_bound (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (d : preserved ar D) (i : preserved ar I) (j : preserved ar J)
    (a : I ≤ D) (b : D ≤ J) (c : H ≤ I) :
    0 ≤ euler (rk I - rk H) (dims ι n - rk J) := by
  simpa only [rk_top] using euler_nonneg_of_solve
    h.keep i j (top_preserved ar) c le_top (solve_above hi h d a b c)

end ThreePlane.Exchange.Triple
