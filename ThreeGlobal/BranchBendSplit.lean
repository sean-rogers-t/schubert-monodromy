module

public import ThreeGlobal.BranchArrowSignSplit
public import ThreeGlobal.BranchCoreDuo

/-!
# Straightening two integral subspaces of possibly unequal dimensions
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ}

abbrev Sq (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R


/-- Split off the portion of P surviving modulo Q. The complementary
projection D kills Q and kills P after reduction. -/
structure Split (P Q : Sq R n) where
  C : Sq R n
  D : Sq R n
  U : Sq R n
  pc : P * C = C
  cc : C * C = C
  cq : C * Q = 0
  dc : D * C = 0
  cd : C * D = 0
  dq : D * Q = 0
  dd : D * D = D
  rest : 1 - D - C = Q * (1 - C)
  left : U * (1-D*P) = 1
  right : (1-D*P) * U = 1

theorem exists_split (P Q : Sq R n) (hp : P*P = P) (hq : Q*Q = Q)
    (ρ : R →ₐ[K] E) [IsLocalHom ρ] :
    ∃ s : Split P Q, (s.D * P).map ρ = 0 := by
  have : IsLocalHom ρ.toRingHom := ⟨fun a => (isUnit_map_iff ρ a).mp⟩
  let M := (1-Q)*P
  obtain ⟨A,B,e⟩ := lift_split ρ.toRingHom M
  let C := P * B * A * (1-Q)
  let D := (1-Q) * (1-C)
  have pc : P * C = C := by simp only [C,← Matrix.mul_assoc,hp]
  have cq : C * Q = 0 := by
    rw [show C = _ from rfl,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hq,sub_self,Matrix.mul_zero]
  have cc : C * C = C := by
    have h : A * ((1-Q)*P) * B = 1 := e
    simp only [Matrix.mul_assoc] at h
    calc
      _ = P * B * (A * ((1-Q) * (P*B))) * A * (1-Q) := by simp only [C,Matrix.mul_assoc]
      _ = _ := by rw [h,Matrix.mul_one]
  have dc : D * C = 0 := by
    rw [show D = _ from rfl,Matrix.mul_assoc,Matrix.sub_mul 1 C,Matrix.one_mul,cc,sub_self,Matrix.mul_zero]
  have cd : C * D = 0 := by
    rw [show D = _ from rfl,← Matrix.mul_assoc,Matrix.mul_sub C 1 Q,Matrix.mul_one,cq,sub_zero,
      Matrix.mul_sub,Matrix.mul_one,cc,sub_self]
  have dq : D * Q = 0 := by
    rw [show D = _ from rfl,Matrix.mul_assoc,Matrix.sub_mul 1 C,Matrix.one_mul,cq,sub_zero,
      Matrix.sub_mul,Matrix.one_mul,hq,sub_self]
  have dd : D * D = D := by
    conv_lhs => arg 2; unfold D
    rw [← Matrix.mul_assoc,Matrix.mul_sub D 1 Q,Matrix.mul_one,dq,sub_zero,Matrix.mul_sub,Matrix.mul_one,dc,sub_zero]
  have rest : 1-D-C = Q*(1-C) := by
    unfold D
    rw [Matrix.sub_mul,Matrix.one_mul]
    abel
  have en : A.map ρ * M.map ρ * B.map ρ = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,e,Matrix.map_one _ (map_zero ρ) (map_one ρ)]
  have z : (D*P).map ρ = 0 := by
    have en' := split_field en le_rfl
    have id : D*P = M - M * (B*A) * M := by
      simp only [D,C,M,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    rw [id,Matrix.map_sub _ (map_sub ρ),sub_eq_zero]
    symm
    convert en' using 1
    simp only [Matrix.map_mul]
  have unit : IsUnit (1-D*P) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff ρ]
    change IsUnit (ρ.toRingHom _)
    rw [ρ.toRingHom.map_det]
    change IsUnit ((1-D*P).map ρ).det
    rw [Matrix.map_sub _ (map_sub ρ),z,sub_zero,Matrix.map_one _ (map_zero ρ) (map_one ρ),det_one]
    exact isUnit_one
  obtain ⟨W,hW⟩ := unit
  exact ⟨⟨C,D,↑W⁻¹,pc,cc,cq,dc,cd,dq,dd,rest,hW ▸ W.inv_val,hW ▸ W.val_inv⟩,z⟩

end Branch.Bend

end ThreePlane.Exchange
