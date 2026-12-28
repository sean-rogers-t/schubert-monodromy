module

public import ThreeGlobal.ExchangeLRProfilesBoth

/-! One-sided rigidity for the pair on a split representation. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable {A B : Packet ι n L}

/-- Split off the extension class while leaving the action on both pieces unchanged. -/
theorem split_at [Fintype ι] [CharZero K] (free : AlgebraicIndependent K (entries ar))
    (hx : Balanced ar X) (ha : preserved ar A) (hb : preserved ar B)
    (ax : A ≤ X) (xb : X ≤ B) :
    ∃ (Y : Packet ι n L) (M : Motions ι n L), X ⊓ Y = A ∧ X ⊔ Y = B ∧
      M ∈ moves (single X) ∧ M ∈ moves (single Y) ∧ clear M X := by
  choose p hp fix using fun v => matrix_projection (X v)
  let Y : Packet ι n L := fun v => B v ⊓ (A v).comap (p v).mulVecLin
  have meet : X ⊓ Y = A := by
    funext v
    apply le_antisymm
    · intro x h
      have hh : p v *ᵥ x ∈ A v := h.2.2
      rwa [fix v x h.1] at hh
    intro x h
    have hx' := ax v h
    refine ⟨hx',xb v hx',?_⟩
    change p v *ᵥ x ∈ A v
    rwa [fix v x hx']
  have join : X ⊔ Y = B := by
    apply le_antisymm (sup_le xb (fun _ => inf_le_left))
    intro v x h
    refine Submodule.mem_sup.mpr ⟨p v *ᵥ x,hp v _,x - p v *ᵥ x,⟨(B v).sub_mem h
      (xb v (hp v _)),?_⟩,add_sub_cancel _ _⟩
    change p v *ᵥ (x - p v *ᵥ x) ∈ A v
    rw [Matrix.mulVec_sub,fix v _ (hp v x),sub_self]
    exact Submodule.zero_mem _
  let M : Motions ι n L := fun b => matrixOf ar b +
    (matrixOf ar b * p (armSource b) - p (armTarget b) * matrixOf ar b)
  have diff (b) (x) : M b *ᵥ x - matrixOf ar b *ᵥ x ∈ X (armTarget b) := by
    simp only [M,Matrix.add_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      add_sub_cancel_left]
    exact (X _).sub_mem (hx.keep b _ (hp _ x)) (hp _ _)
  have keep (b) (x) (h : x ∈ X (armSource b)) : M b *ᵥ x = matrixOf ar b *ᵥ x := by
    simp only [M,Matrix.add_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      fix _ x h,fix _ _ (hx.keep b x h),sub_self,add_zero]
  refine ⟨Y,M,meet,join,?_,?_,?_⟩
  · intro b _ x h
    rw [keep b x h]
    exact hx.keep b x h
  · intro b _ x h
    constructor
    · have := (B _).add_mem (xb _ (diff b x)) (hb b x h.1)
      rwa [sub_add_cancel] at this
    change p (armTarget b) *ᵥ (M b *ᵥ x) ∈ A (armTarget b)
    have hx' : p (armSource b) *ᵥ x ∈ A (armSource b) := h.2
    simp only [M,Matrix.add_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_add,
      Matrix.mulVec_sub,fix _ _ (hp _ _),fix _ _ (hx.keep b _ (hp _ _)),add_sub_cancel]
    exact ha b _ hx'
  intro Z h
  have rigid := hx.rigid free Z (by
    intro v x hx'
    rw [show x = 0 from hx',Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top)
  apply fun h => fun v _ => rigid h v
  intro b x hx'
  have hv : deltaAt (arrows M) Z b *ᵥ x ∈ X (armTarget b) :=
    h b (Set.mem_univ _) x hx'
  rw [deltaAt,mat,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,keep b x hx'] at hv
  rw [deltaAt,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have t := (X _).add_mem hv (diff b (Z (armSource b) *ᵥ x))
  rwa [sub_add_sub_cancel] at t

end ThreePlane.Compute.LR.Profiles
