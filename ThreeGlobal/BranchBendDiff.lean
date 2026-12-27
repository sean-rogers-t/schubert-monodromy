module

public import ThreeGlobal.BranchBendArrow

/-!
# A mixed rank loss produces an intertwiner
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

variable {A B : Sq L m} (t : Split A B)
    {M : Matrix (Fin m) (Fin n) L}


theorem differential (ha : A*A = A) (hp : P*P = P)
    (h : Carries M P.mulVecLin.range A.mulVecLin.range)
    (k : Carries M Q.mulVecLin.range B.mulVecLin.range)
    (hx : x ∈ s.corrected.mulVecLin.range ⊓ Q.mulVecLin.range) :
    (t.Y * s.adjust t M - s.adjust t M * s.Y) *ᵥ x ∈
      t.corrected.mulVecLin.range ⊔ B.mulVecLin.range := by
  have im : t.D *ᵥ (s.adjust t M *ᵥ (s.Y *ᵥ x)) = t.D *ᵥ (M *ᵥ (s.Y *ᵥ x)) := by
    have d : s.D *ᵥ (s.Y *ᵥ x) = s.Y *ᵥ x := by rw [mulVec_mulVec,s.DY]
    rw [s.correction,d,sub_self,mulVec_zero,mulVec_zero,sub_zero,t.rest,← mulVec_mulVec,
      mulVec_add,t.kill_Q (show B *ᵥ _ ∈ B.mulVecLin.range from ⟨_,rfl⟩),add_zero]
  rw [t.total ha,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_sub,im,
    mulVec_mulVec _ t.D t.Y,t.DY,s.on_H t ha hp h hx.1,mulVec_sub,
    t.Y_into ha (h _ (s.back hx.1)),t.kill_C,sub_zero,s.Y_apply,mulVec_sub,mulVec_sub,
    t.kill_Q (k _ hx.2),sub_zero,sub_self]

theorem unchanged (ha : A*A = A) (hp : P*P = P)
    (h : Carries M P.mulVecLin.range A.mulVecLin.range)
    (k : Carries M Q.mulVecLin.range B.mulVecLin.range)
    (z : s.D*P = 0) (w : t.D*A = 0) : s.adjust t M = M := by
  have c : t.D * M * (1-s.D) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let v : Fin n → L := Pi.single i 1
    have m : v - s.D *ᵥ v ∈ s.corrected.mulVecLin.range ⊔ Q.mulVecLin.range := by
      rw [s.total hp,mulVec_sub,mulVec_mulVec,s.dd,sub_self]
    rw [(s.trivial z).1] at m
    have n : M *ᵥ (v - s.D *ᵥ v) ∈ t.corrected.mulVecLin.range ⊔ B.mulVecLin.range := by
      rw [(t.trivial w).1]
      obtain ⟨u,hu,y,hy,eq⟩ := Submodule.mem_sup.mp m
      rw [← eq,mulVec_add]
      exact Submodule.mem_sup.mpr ⟨_,h _ hu,_,k _ hy,rfl⟩
    rw [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,zero_mulVec]
    exact (t.total ha).mp n
  rw [adjust,c,(s.trivial z).2,Matrix.mul_zero,add_zero,sub_zero]

end Split
end Branch.Bend

end ThreePlane.Exchange
