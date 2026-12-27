module

public import ThreeGlobal.BranchBendSplit

/-!
# The corrected projector and the displacement operator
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


def S := 1 - s.D * P
def Y := s.U - 1
def corrected := s.S * P * s.U

theorem idem (hp : P * P = P) : s.corrected * s.corrected = s.corrected := by
  have us : s.U*s.S = 1 := s.left
  simp only [corrected,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s.U,us,Matrix.one_mul,← Matrix.mul_assoc P,hp]

def map (j : R →ₐ[K] L) : Split (P.map j) (Q.map j) where
  C := s.C.map j
  D := s.D.map j
  U := s.U.map j
  pc := by rw [← Matrix.map_mul,s.pc]
  cc := by rw [← Matrix.map_mul,s.cc]
  cq := by rw [← Matrix.map_mul,s.cq,Matrix.map_zero _ (map_zero j)]
  dc := by rw [← Matrix.map_mul,s.dc,Matrix.map_zero _ (map_zero j)]
  cd := by rw [← Matrix.map_mul,s.cd,Matrix.map_zero _ (map_zero j)]
  dq := by rw [← Matrix.map_mul,s.dq,Matrix.map_zero _ (map_zero j)]
  dd := by rw [← Matrix.map_mul,s.dd]
  rest := by
    simpa only [Matrix.map_one _ (map_zero j) (map_one j),Matrix.map_sub _ (map_sub j),
      Matrix.map_mul] using congrArg (fun A => Matrix.map A j) s.rest
  left := by
    simpa only [Matrix.map_one _ (map_zero j) (map_one j),Matrix.map_sub _ (map_sub j),
      Matrix.map_mul] using congrArg (fun A => Matrix.map A j) s.left
  right := by
    simpa only [Matrix.map_one _ (map_zero j) (map_one j),Matrix.map_sub _ (map_sub j),
      Matrix.map_mul] using congrArg (fun A => Matrix.map A j) s.right

theorem corrected_map (j : R →ₐ[K] L) :
    s.corrected.map j = (s.map j).corrected := by
  simp only [corrected,S,Matrix.map_mul,Matrix.map_one _ (map_zero j) (map_one j),
    Matrix.map_sub _ (map_sub j)]
  rfl

theorem DY : s.D * s.Y = s.Y := by
  have h : s.Y = s.D * P * s.U := by
    have w := s.right
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_iff_eq_add] at w
    exact sub_eq_iff_eq_add.mpr (w.trans (add_comm _ _))
  conv_lhs => rw [h]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.dd,← h]

theorem UC : s.U * s.C = s.C := by
  have h : s.S * s.C = s.C := by
    rw [S,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,s.pc,s.dc,sub_zero]
  have l : s.U * s.S = 1 := s.left
  exact (congrArg (s.U * ·) h).symm.trans (by rw [← Matrix.mul_assoc,l,Matrix.one_mul])

theorem trivial (h : s.D*P = 0) : s.corrected = P ∧ s.Y = 0 := by
  have u := s.left
  rw [h,sub_zero,Matrix.mul_one] at u
  rw [corrected,S,h,sub_zero,Matrix.one_mul,u,Matrix.mul_one,Y,u,sub_self]
  exact ⟨rfl,rfl⟩

end Split
end Branch.Bend

end ThreePlane.Exchange
