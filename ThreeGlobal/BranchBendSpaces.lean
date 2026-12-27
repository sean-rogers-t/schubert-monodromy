module

public import ThreeGlobal.BranchBendMap

/-!
# The intersection and sum after removing the excess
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


theorem smulP (hp : P * P = P) (hx : x ∈ P.mulVecLin.range) :
    s.S *ᵥ x = x - s.D *ᵥ x := by
  obtain ⟨y,rfl⟩ := hx
  rw [S,mulVecLin_apply,sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_mulVec _ P P,hp]

theorem into (hx : x ∈ P.mulVecLin.range) :
    s.S *ᵥ x ∈ s.corrected.mulVecLin.range := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨s.S *ᵥ z,?_⟩
  have us : s.U*s.S = 1 := s.left
  rw [mulVecLin_apply,corrected,mulVec_mulVec,Matrix.mul_assoc _ s.U,us,Matrix.mul_one,
      mulVecLin_apply,mulVec_mulVec]

theorem back (hx : x ∈ s.corrected.mulVecLin.range) :
    s.U *ᵥ x ∈ P.mulVecLin.range := by
  obtain ⟨z,rfl⟩ := hx
  have us : s.U*s.S = 1 := s.left
  refine ⟨s.U *ᵥ z,?_⟩
  simp only [mulVecLin_apply,mulVec_mulVec,corrected,← Matrix.mul_assoc,us,Matrix.one_mul]

theorem fixed_C (x : Fin n → L) : s.C *ᵥ x ∈ s.corrected.mulVecLin.range := by
  have h : s.S * s.C = s.C := by
    rw [S,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,s.pc,s.dc,sub_zero]
  have m : s.C *ᵥ x ∈ P.mulVecLin.range := ⟨s.C *ᵥ x,by rw [mulVecLin_apply,mulVec_mulVec,s.pc]⟩
  have e := s.into m
  rwa [mulVec_mulVec,h] at e

theorem in_Q (x : Fin n → L) : (x - s.D *ᵥ x) - s.C *ᵥ x ∈ Q.mulVecLin.range := by
  refine ⟨(1-s.C) *ᵥ x,?_⟩
  rw [mulVecLin_apply,mulVec_mulVec,← s.rest,sub_mulVec,sub_mulVec,one_mulVec]

theorem kill_H (hp : P * P = P) (hx : x ∈ s.corrected.mulVecLin.range) : s.D *ᵥ x = 0 := by
  have h := s.smulP hp (s.back hx)
  have w : s.S * s.U = 1 := s.right
  rw [mulVec_mulVec,w,one_mulVec] at h
  conv_lhs => arg 2; rw [h]
  rw [mulVec_sub,mulVec_mulVec _ s.D s.D,s.dd,sub_self]

theorem kill_Q (hx : x ∈ Q.mulVecLin.range) : s.D *ᵥ x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [mulVecLin_apply,mulVec_mulVec,s.dq,zero_mulVec]

theorem total (hp : P * P = P) :
    x ∈ s.corrected.mulVecLin.range ⊔ Q.mulVecLin.range ↔ s.D *ᵥ x = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [mulVec_add,s.kill_H hp hu,s.kill_Q hv,add_zero]
  intro e
  exact ⟨_,s.fixed_C x,_,s.in_Q x,by rw [e,sub_zero]; abel⟩

end Split
end Branch.Bend

end ThreePlane.Exchange
