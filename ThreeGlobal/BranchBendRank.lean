module

public import ThreeGlobal.BranchBendSpaces

/-!
# The normal map records exactly the lost dimension
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ}



namespace Split
variable {P Q : Sq L n} (s : Split P Q) {x : Fin n → L}


theorem Y_apply (x : Fin n → L) : s.Y *ᵥ x = s.U *ᵥ x - x := by
  rw [Y,sub_mulVec,one_mulVec]

theorem Y_into (hp : P * P = P) (hx : x ∈ P.mulVecLin.range) :
    s.Y *ᵥ (s.S *ᵥ x) = s.D *ᵥ x := by
  have us : s.U * s.S = 1 := s.left
  rw [s.Y_apply,mulVec_mulVec,us,one_mulVec,s.smulP hp hx,sub_sub_cancel]

theorem kill_C (x : Fin n → L) : s.Y *ᵥ (s.C *ᵥ x) = 0 := by
  rw [s.Y_apply,mulVec_mulVec,s.UC,sub_self]

theorem lost (hp : P * P = P) :
    (s.corrected.mulVecLin.range ⊔ Q.mulVecLin.range) ⊔
      (s.corrected.mulVecLin.range ⊓ Q.mulVecLin.range).map s.Y.mulVecLin =
      P.mulVecLin.range ⊔ Q.mulVecLin.range := by
  let H := s.corrected.mulVecLin.range
  let T := Q.mulVecLin.range
  let A := P.mulVecLin.range ⊔ T
  have l : H ≤ A := by
    intro u hu
    have d := s.in_Q u
    rw [s.kill_H hp hu,sub_zero] at d
    exact Submodule.mem_sup.mpr ⟨_,⟨s.C *ᵥ u,by
      rw [mulVecLin_apply,mulVec_mulVec,s.pc]⟩,_,d,by abel⟩
  apply le_antisymm
  · apply sup_le (sup_le l le_sup_right)
    rintro _ ⟨y,⟨hy,_⟩,rfl⟩
    rw [mulVecLin_apply,s.Y_apply]
    exact A.sub_mem ((le_sup_left : P.mulVecLin.range ≤ A) (s.back hy)) (l hy)
  apply sup_le _ (le_sup_right.trans le_sup_left)
  intro u hu
  have q := s.in_Q u
  rw [← s.smulP hp hu] at q
  have w : s.S *ᵥ u - s.C *ᵥ u ∈ H ⊓ T :=
    ⟨H.sub_mem (s.into hu) (s.fixed_C u),q⟩
  exact Submodule.mem_sup.mpr ⟨_, (le_sup_left : H ≤ H ⊔ T) (s.into hu),_,
    ⟨_,w,rfl⟩,by rw [mulVecLin_apply,mulVec_sub,s.kill_C,s.Y_into hp hu,
      sub_zero,s.smulP hp hu,sub_add_cancel]⟩

end Split
end Branch.Bend

end ThreePlane.Exchange
