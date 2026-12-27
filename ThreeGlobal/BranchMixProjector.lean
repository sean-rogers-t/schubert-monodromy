module

public import ThreeGlobal.BranchCoreDuo

/-!
# Integral charts for images of projectors

The ranks of a projector and its complement can only drop upon
specialization. Their sum is constant, so neither can drop. A pivot
in the residue field now gives a split frame for the image over the
original local ring.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}
    {ar b : ι → Arrows n L} {a : ι → Arrows n E}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}

/-- Evaluate the image of a matrix at every vertex. -/
def imageAt (P : Changes ι n R) (j : R →ₐ[K] L) : Packet ι n L :=
  fun v => ((P v).map j).mulVecLin.range

theorem rank_complementary (M : Matrix (Fin m) (Fin m) L) (h : M * M = M) :
    M.rank + (1 - M).rank = m := by
  have eq : M.mulVecLin.ker = (1 - M).mulVecLin.range := by
    ext v
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    constructor
    · intro hv
      exact ⟨v,by rw [Matrix.mulVecLin_apply,sub_mulVec,one_mulVec,hv,sub_zero]⟩
    rintro ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,h,sub_self,
      Matrix.zero_mulVec]
  have sum := M.mulVecLin.finrank_range_add_finrank_ker
  rwa [eq,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,finrank_pi,
    Fintype.card_fin] at sum

theorem projector_rank (M : Matrix (Fin m) (Fin m) R) (h : M * M = M)
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) [IsLocalHom ρ] :
    (M.map j).rank = (M.map ρ).rank := by
  have eq (T : Type) [Field T] [Algebra K T] (f : R →ₐ[K] T) :
      (M.map f).rank + ((1 - M).map f).rank = m := by
    rw [Matrix.map_sub _ (map_sub f),Matrix.map_one _ (map_zero f) (map_one f)]
    exact rank_complementary _ (by rw [← Matrix.map_mul,h])
  have h₁ := eq L j
  have h₂ := eq E ρ
  have h₃ := split_rank M j ρ
  have h₄ := split_rank (1-M) j ρ
  omega

theorem imageAt_rank (P : Changes ι n R) (hp : ∀ v, P v * P v = P v)
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) [IsLocalHom ρ] :
    rk (imageAt P j) = rk (imageAt P ρ) := by
  funext v
  rw [rk,rk,imageAt,imageAt,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,
    projector_rank _ (hp v) j ρ]

theorem good_of_rank_preserved {M : Matrix (Fin m) (Fin m) R}
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (eq : (M.map j).rank = (M.map ρ).rank) :
    Good (M.map ρ).rank M.mulVecLin.range := by
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨S,T,h⟩ := split_select (M := M) (w := ρ.toRingHom) rfl
  have e : S.map j * M.map j * T.map j = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
  have inv : M * T * (S * M) = M := by
    have a := field_inner e eq
    rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul] at a
    rw [← Matrix.mul_assoc,Matrix.mul_assoc M T S]
    exact Matrix.ext fun i k => hj (congrFun (congrFun a i) k)
  refine ⟨M*T,S,by rw [← Matrix.mul_assoc,h],?_⟩
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨T *ᵥ u,Matrix.mulVec_mulVec u M T⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨(S*M) *ᵥ u,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,inv]; rfl⟩

end ThreePlane.Exchange.Branch
