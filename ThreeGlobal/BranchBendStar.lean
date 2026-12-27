module

public import ThreeGlobal.BranchBendDiff
public import ThreeGlobal.BranchMixProjector
public import ThreeGlobal.BranchMixLine

/-!
# Straightening on a star of arbitrary rank
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ}



variable {P Q : Changes ι n R} (s : ∀ v, Split (P v) (Q v))
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E)


def adjusted : Changes ι n R := fun v => (s v).corrected

def outer : Changes ι n R := fun v => 1 - (s v).D

def velocity : Changes ι n L := fun v => ((s v).map j).Y

theorem adjusted_idem (hp : ∀ v, P v * P v = P v) (v) :
    adjusted s v * adjusted s v = adjusted s v := (s v).idem (hp v)

theorem outer_idem (v) : outer s v * outer s v = outer s v := by
  rw [outer,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,(s v).dd,sub_self,
    sub_zero]

theorem adjusted_ρ (zero : ∀ v, ((s v).D * P v).map ρ = 0) :
    imageAt (adjusted s) ρ = imageAt P ρ := by
  funext v
  rw [imageAt,adjusted,Split.corrected_map,
    ((s v).map ρ).trivial (by exact (Matrix.map_mul.symm.trans (zero v))) |>.1]
  rfl

theorem outer_eq (hp : ∀ v, P v * P v = P v) :
    imageAt (adjusted s) j ⊔ imageAt Q j = imageAt (outer s) j := by
  funext v
  let t := (s v).map j
  apply Submodule.ext
  intro z
  have h : (P v).map j * (P v).map j = (P v).map j := by rw [← Matrix.map_mul,hp]
  rw [Pi.sup_apply,imageAt,adjusted,Split.corrected_map,imageAt,imageAt,outer,
    Matrix.map_sub _ (map_sub j),Matrix.map_one _ (map_zero j) (map_one j),t.total h]
  change t.D *ᵥ z = 0 ↔ z ∈ (1-t.D).mulVecLin.range
  constructor
  · intro e
    exact ⟨z,by rw [mulVecLin_apply,sub_mulVec,one_mulVec,e,sub_zero]⟩
  rintro ⟨y,rfl⟩
  rw [mulVecLin_apply,sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,t.dd,sub_self]

theorem dimension (hp : ∀ v, P v * P v = P v) [IsLocalHom ρ]
    (zero : ∀ v, ((s v).D * P v).map ρ = 0) :
    relativeRank (imageAt (adjusted s) j) (imageAt Q j) (velocity s j) =
      rk (imageAt P j ⊔ imageAt Q j) - rk (imageAt P ρ ⊔ imageAt Q ρ) := by
  have h : (imageAt (adjusted s) j ⊔ imageAt Q j) ⊔ (fun v =>
      ((imageAt (adjusted s) j ⊓ imageAt Q j) v).map ((velocity s j) v).mulVecLin) =
      imageAt P j ⊔ imageAt Q j := by
    funext v
    simp only [Pi.sup_apply,Pi.inf_apply,imageAt,adjusted,Split.corrected_map]
    exact ((s v).map j).lost (by rw [← Matrix.map_mul,hp])
  rw [relativeRank,h,outer_eq s j hp,imageAt_rank _ (outer_idem s) j ρ,
    ← outer_eq s ρ hp,adjusted_ρ s ρ zero]

end Branch.Bend

end ThreePlane.Exchange
