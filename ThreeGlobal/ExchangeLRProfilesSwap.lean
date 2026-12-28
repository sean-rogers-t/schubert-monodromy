module

public import ThreeGlobal.ExchangeLRProfilesBoth

/-! Transferring the rigidity witness to the opposite point of the pair. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable {M : Motions ι n L}
    {g : ∀ v : ArmVertex ι n, GeneralLinearGroup (Fin (armDim v)) L}

def twist (g : ∀ v : ArmVertex ι n, GeneralLinearGroup (Fin (armDim v)) L)
    (M : Motions ι n L) : Motions ι n L :=
  fun b => (g (armTarget b)).val * M b * ((g (armSource b))⁻¹).val

theorem twist_moves (e : ∀ v, (X v).map (g v).val.mulVecLin = Y v)
    (h : M ∈ moves (single X)) : twist g M ∈ moves (single Y) := by
  intro b _ x hx
  rw [← e] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [← e]
  refine ⟨_,h b (Set.mem_univ _) z hz,?_⟩
  rw [twist,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec z,Matrix.mulVec_mulVec z,Units.inv_mul,Matrix.one_mulVec]

theorem twist_clear (e : ∀ v, (X v).map (g v).val.mulVecLin = Y v)
    (h : clear M X) : clear (twist g M) Y := by
  intro Z hz
  let W : Changes ι n L := fun v => ((g v)⁻¹).val * Z v * (g v).val
  have back (v) (x) (hx : x ∈ Y v) : ((g v)⁻¹).val *ᵥ x ∈ X v := by
    rw [← e] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rwa [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  have lift (v) (x) (hx : x ∈ X v) : (g v).val *ᵥ x ∈ Y v :=
    (e v) ▸ (show (g v).val *ᵥ x ∈ (X v).map (g v).val.mulVecLin from ⟨x,hx,rfl⟩)
  have hw : delta (arrows M) W ∈ moves (single X) := by
    intro b _ x hx
    have e' : deltaAt (arrows M) W b =
        ((g (armTarget b))⁻¹).val * deltaAt (arrows (twist g M)) Z b * (g (armSource b)).val := by
      simp only [deltaAt,mat,twist,W,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
        Units.inv_mul,Matrix.mul_one,← Matrix.mul_assoc ((g (armTarget b))⁻¹).val
          (g (armTarget b)).val,Matrix.one_mul]
    change deltaAt (arrows M) W b *ᵥ x ∈ _
    rw [e',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact back _ _ (hz b (Set.mem_univ _) _ (lift _ x hx))
  intro v _ x hx
  rw [← e] at hx
  obtain ⟨z,he,rfl⟩ := hx
  have t := lift v _ (h W hw v (Set.mem_univ _) z he)
  unfold W at t
  rwa [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,
    Matrix.one_mul,← Matrix.mulVec_mulVec] at t

theorem swap [Fintype ι] [Infinite L] (e : rk X = rk Y) (mx : M ∈ moves (single X))
    (my' : M ∈ moves (single Y)) (cm : clear M X) :
    ∃ R : Motions ι n L, R ∈ moves (ThreePlane.Exchange.joint X Y) ∧ clear R X ∧ clear R Y := by
  have eq (v) : finrank L ↥(X v) = finrank L ↥(Y v) := Int.ofNat_inj.mp (congrFun e v)
  choose g gx gy using fun v => Algorithm.Joint.align_planes (H := X v)
    (P := Y v) (H' := Y v) (P' := X v) rfl rfl (eq v).symm (eq v) (by rw [inf_comm])
  exact together mx my' (twist_moves gy my') (twist_moves gx mx) cm (twist_clear gx cm)

end ThreePlane.Compute.LR.Profiles
