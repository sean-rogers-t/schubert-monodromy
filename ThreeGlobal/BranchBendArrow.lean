module

public import ThreeGlobal.BranchBendRank

/-!
# Corrected arrows preserve both straightened subobjects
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
variable {P Q : Sq R n} (s : Split P Q)


variable {A B : Sq R m} (t : Split A B)

/-- Project the change on the target to the second subspace and remove
the component of the original image outside the straightened sum. -/
def adjust (M : Matrix (Fin m) (Fin n) R) :=
  M + (1-t.D-t.C)*M*s.Y - t.D*M*(1-s.D)

theorem adjust_map (M : Matrix (Fin m) (Fin n) R) (j : R →ₐ[K] L) :
    (s.adjust t M).map j = (s.map j).adjust (t.map j) (M.map j) := by
  simp only [adjust,Matrix.map_mul,Matrix.map_one _ (map_zero j) (map_one j),
    Matrix.map_sub _ (map_sub j), Matrix.map_add _ (map_add j),Y]
  rfl

section Field

variable {P Q : Sq L n} {A B : Sq L m} (s : Split P Q) (t : Split A B)
    {M : Matrix (Fin m) (Fin n) L} {x : Fin n → L}

theorem correction (x : Fin n → L) :
    s.adjust t M *ᵥ x =
      M *ᵥ x + ((1 - t.D - t.C) *ᵥ (M *ᵥ (s.Y *ᵥ x))) -
        t.D *ᵥ (M *ᵥ (x - s.D *ᵥ x)) := by
  simp only [adjust,sub_mulVec,add_mulVec,← mulVec_mulVec,one_mulVec]

theorem on_H (ha : A*A = A) (hp : P*P = P)
    (h : Carries M P.mulVecLin.range A.mulVecLin.range)
    (hx : x ∈ s.corrected.mulVecLin.range) :
    s.adjust t M *ᵥ x = t.S *ᵥ (M *ᵥ (s.U *ᵥ x)) - t.C *ᵥ (M *ᵥ (s.Y *ᵥ x)) := by
  rw [s.correction,t.smulP ha (h _ (s.back hx)),s.kill_H hp hx,sub_zero,s.Y_apply]
  simp only [mulVec_sub,sub_mulVec,one_mulVec]
  abel

theorem left_keeps (ha : A*A = A) (hp : P*P = P)
    (h : Carries M P.mulVecLin.range A.mulVecLin.range) :
    Carries (s.adjust t M) s.corrected.mulVecLin.range t.corrected.mulVecLin.range := by
  intro z hz
  rw [s.on_H t ha hp h hz]
  exact t.corrected.mulVecLin.range.sub_mem (t.into (h _ (s.back hz))) (t.fixed_C _)

theorem right_keeps (h : Carries M Q.mulVecLin.range B.mulVecLin.range) :
    Carries (s.adjust t M) Q.mulVecLin.range B.mulVecLin.range := by
  intro z hz
  rw [s.correction,s.kill_Q hz,sub_zero,t.kill_Q (h _ hz),sub_zero,t.rest,← mulVec_mulVec]
  exact B.mulVecLin.range.add_mem (h _ hz) ⟨_,rfl⟩

end Field

end Split
end Branch.Bend

end ThreePlane.Exchange
