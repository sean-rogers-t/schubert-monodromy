module

public import ThreeGlobal.BranchCoreProjector
public import ThreeGlobal.PairMarked

/-!
# A constant rank comparison over a local ring

The generic-to-special rank inequality for a matrix becomes equality
exactly when a maximal special pivot gives an inner inverse. Two such
pivots force agreement on the common intersection after taking a
normalized difference.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}


section Square

variable {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} [IsLocalHom ρ]

theorem split_rank (M : Matrix (Fin m) (Fin m) R) (j : R →ₐ[K] L) (ρ : R →ₐ[K] E)
    [IsLocalHom ρ] : (M.map ρ).rank ≤ (M.map j).rank := by
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨S,T,h⟩ := split_select (M := M) (w := ρ.toRingHom) rfl
  have e : S.map j * M.map j * T.map j = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
  have r := (rank_mul_le_left _ (T.map j)).trans (rank_mul_le_right (S.map j) (M.map j))
  rw [e,rank_one,Fintype.card_fin] at r
  exact r

theorem field_inner {M : Matrix (Fin m) (Fin m) L}
    {S : Matrix (Fin n) (Fin m) L} {T : Matrix (Fin m) (Fin n) L}
    (h : S * M * T = 1) (hr : M.rank = n) : M * (T * S) * M = M := by
  have ht : n ≤ (M * T).rank := by
    have e := rank_mul_le_right S (M * T)
    rwa [← Matrix.mul_assoc,h,rank_one,Fintype.card_fin] at e
  have le : (M*T).mulVecLin.range ≤ M.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T *ᵥ x,mulVec_mulVec x M T⟩
  have eq : (M*T).mulVecLin.range = M.mulVecLin.range :=
    Submodule.eq_of_le_of_finrank_le le (by rw [finrank_range_mulVecLin,finrank_range_mulVecLin]; exact hr.le.trans ht)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mul_assoc M T S,← mulVec_mulVec,← mulVec_mulVec]
  apply range_proj (X := M*T) (D := S) (by rw [← Matrix.mul_assoc,h])
  rw [eq]
  exact ⟨_,rfl⟩

theorem split_inner (hj : Function.Injective j) {M : Matrix (Fin m) (Fin m) R}
    (eq : (M.map j).rank = (M.map ρ).rank) : ∃ T, M * T * M = M := by
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨S,T,h⟩ := split_select (M := M) (w := ρ.toRingHom) rfl
  refine ⟨T * S,?_⟩
  have e : S.map j * M.map j * T.map j = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
  have inv := field_inner e eq
  rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul] at inv
  exact Matrix.ext fun i k => hj (congrFun (congrFun inv i) k)


/-- The normalized difference carries the special kernel into the
special image. There is no assumption that the scalar is a uniformizer. -/
theorem flat_difference [IsDomain R] (hj : Function.Injective j)
    {M N Z : Matrix (Fin m) (Fin m) R} {u : R} (hu : u ≠ 0)
    (diff : N - M = u • Z) (red : N.map ρ = M.map ρ)
    (rm : (M.map j).rank = (M.map ρ).rank) (rn : (N.map j).rank = (N.map ρ).rank)
    (x) (hx : M.map ρ *ᵥ x = 0) :
    Z.map ρ *ᵥ x ∈ (M.map ρ).mulVecLin.range := by
  obtain ⟨T,hT⟩ := split_inner hj rm
  obtain ⟨U,hU⟩ := split_inner hj rn
  have er : M * (1 - T*M) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hT,sub_self]
  have el : (1 - N*U) * N = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hU,sub_self]
  have both : (1-N*U) * Z * (1-T*M) = 0 := by
    apply smul_right_injective _ hu
    change u • ((1-N*U) * Z * (1-T*M)) = u • (0 : Matrix (Fin m) (Fin m) R)
    rw [smul_zero,← Matrix.smul_mul,← Matrix.mul_smul,← diff,
      Matrix.mul_sub _ N M,el,zero_sub,Matrix.neg_mul,Matrix.mul_assoc,er,Matrix.mul_zero,neg_zero]
  have e := congrArg (fun B : Matrix (Fin m) (Fin m) R => (B.map ρ) *ᵥ x) both
  simp only [Matrix.map_mul,Matrix.map_sub _ (map_sub ρ),Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _),red] at e
  rw [← mulVec_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec x (T.map ρ) (M.map ρ),hx,
    mulVec_zero,sub_zero,← mulVec_mulVec,sub_mulVec,one_mulVec,zero_mulVec,
    sub_eq_zero,← mulVec_mulVec] at e
  exact ⟨_,e.symm⟩

end Square

end Branch

end ThreePlane.Exchange
