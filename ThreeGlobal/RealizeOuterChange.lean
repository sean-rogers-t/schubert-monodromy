module

public import ThreeGlobal.RealizeOuterNormalize
public import ThreeGlobal.RealizeBundle

/-!
# Change of field for the outer planes and flags
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize.Spread

open Submodule ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge

variable {K L E ι : Type} [Field K] [Field E] [Field L] [Algebra E L] {d n : ℕ}

theorem matrix_over (A : Mat E d n) :
    (A.map (algebraMap E L)).mulVecLin = overMap L A.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [overMap_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col]
  rfl

theorem range_over (A : Mat E d n) :
    (A.map (algebraMap E L)).mulVecLin.range = planeOver (algebraMap E L) A.mulVecLin.range :=
  (ThreePlane.Pair.extend_range (algebraMap E L) A).symm

theorem plane_map (A : Mat E d n) (P : Submodule E (Vector E n)) :
    planeOver (algebraMap E L) (P.map A.mulVecLin) =
      (planeOver (algebraMap E L) P).map (A.map (algebraMap E L)).mulVecLin := by
  rw [matrix_over,planeOver,planeOver,Submodule.map_span,Set.image_image]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,overMap_const _ x⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,(overMap_const _ x).symm⟩

theorem flag_over (x : ↥(strictIndices ι n) → E) (i : ι) (t : ℕ) :
    flag (cellFrame (cellOver L (algebraMap E L ∘ x)) i) t =
      planeOver (algebraMap E L) (flag (cellFrame (cellOver E x) i) t) := by
  change _ = fieldImage (Algebra.ofId E L) _
  rw [flag,flag,step,step,fieldImage_span,Set.image_image]
  congr 1
  apply congrArg (fun f => f '' {j : Fin n | j.val < t})
  funext j a
  rw [cellFrame,cellFrame,basisOfColumns_coe,basisOfColumns_coe]
  simp only [lower]
  split
  next h =>
    have m : (i,j,a) ∈ strictIndices ι n := h
    rw [cellOver_strict L _ ⟨_,m⟩,cellOver_strict E x ⟨_,m⟩]
    simp
  split <;> simp

variable [Algebra K E] [Algebra K L] [IsScalarTower K E L]

theorem chart_over {x : ↥(strictIndices ι n) → E} {f : Generic K ι n →ₐ[K] E}
    (hf : Chart K x f) : Chart K (algebraMap E L ∘ x) ((IsScalarTower.toAlgHom K E L).comp f) := by
  let u := IsScalarTower.toAlgHom K E L
  change u.toRingHom.comp (f.toRingHom.comp _) = _
  rw [show f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) = _ from hf]
  exact congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval x u)

end ThreePlane.Exchange.Realize.Spread
