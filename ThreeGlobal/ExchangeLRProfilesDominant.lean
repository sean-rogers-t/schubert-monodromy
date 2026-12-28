module

public import ThreeGlobal.ExchangeLRProfilesOpen
public import ThreeGlobal.ExchangeLRProfilesSwap
public import ThreeGlobal.ExchangeLRProfilesSplit
public import ThreeGlobal.ExchangeLRJointActual

/-! Dominance in characteristic zero from two rigid packets and zero joint excess. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Algorithm
variable [Fintype ι] [Encodable ι] [DecidableEq ι]

theorem dominant {H P : Packet ι n ℂ} {M : Motions ι n ℂ}
    (keep : M ∈ moves (ThreePlane.Exchange.joint H P)) (h : clear M H)
    (p : clear M P) (zero : excess (ThreePlane.Exchange.joint H P) = 0) :
    Joint.pair (rk H) (rk P) (rk (H ⊓ P)) = true := by
  obtain ⟨u,g,N,free,hg,hn,eq⟩ := lift_free keep (meeting_motion h p zero)
  let push := fun (X : Packet ι n ℂ) (v) => (X v).map (g v).mulVecLin
  have inj (v) := Matrix.mulVec_injective_of_isUnit (hg v)
  have rank (X : Packet ι n ℂ) : rk (push X) = rk X := by
    funext v
    exact congrArg Nat.cast (Submodule.equivMapOfInjective _ (inj v) (X v)).finrank_eq.symm
  have fixed (X : Packet ι n ℂ) (e : N ∈ moves (single X)) : preserved u (push X) := by
    rintro b _ ⟨x,hx,rfl⟩
    refine ⟨_,e b (Set.mem_univ _) x hx,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,eq]
  apply (Joint.pair_iff free _ _ _).mpr
  refine ⟨⟨push H,fixed H (fun b t => (hn b t).1),rank H⟩,
    ⟨push P,fixed P (fun b t => (hn b t).2),rank P⟩,?_⟩
  have e : push H ⊓ push P = push (H ⊓ P) := funext fun v =>
    (Submodule.map_inf _ (inj v)).symm
  exact (congrArg rk e).trans (rank _)


end ThreePlane.Compute.LR.Profiles
