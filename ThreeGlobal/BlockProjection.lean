module

public import ThreeGlobal.ProfileRank
public import Mathlib.LinearAlgebra.Trace

/-!
# Polynomial witnesses for the dimension of a sum

Over a field of characteristic zero an idempotent has trace equal to
the dimension of its image. Three square auxiliary matrices S, X, Y
certify the dimension of the sum of two column spaces. The equations
work for arbitrary matrices P and Q, including singular matrices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Blocks

open Module LinearMap

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

variable {n : ℕ} {L : Type} [Field L]

def space (P : Mat n L) := LinearMap.range P.mulVecLin

def projection (W : Submodule L (Fin n → L)) : Mat n L :=
  let T := W.exists_isCompl.choose
  LinearMap.toMatrix' (W.projection T (W.exists_isCompl.choose_spec))

theorem projection_map (W : Submodule L (Fin n → L)) :
    (projection W).mulVecLin =
      W.projection W.exists_isCompl.choose W.exists_isCompl.choose_spec := by
  exact LinearMap.mulVecLin_toMatrix' _

theorem projection_space (W : Submodule L (Fin n → L)) : space (projection W) = W := by
  rw [space,projection_map,Submodule.range_projection]

theorem projection_fixed (W : Submodule L (Fin n → L)) (P : Mat n L)
    (h : space P ≤ W) : projection W * P = P := by
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul,projection_map]
  exact LinearMap.ext fun x => Submodule.projection_apply_of_mem_left _ (h ⟨x,rfl⟩)

theorem projection_idem (W : Submodule L (Fin n → L)) :
    projection W * projection W = projection W :=
  projection_fixed W _ (projection_space W).le

theorem trace_space {S : Mat n L} (h : S * S = S) :
    S.trace = (finrank L (space S) : L) := by
  have h' : IsIdempotentElem S.mulVecLin := by
    change S.mulVecLin.comp S.mulVecLin = _
    rw [← Matrix.mulVecLin_mul,h]
  rw [← Matrix.trace_mulVecLin_eq]
  exact h'.isProj_range.trace

theorem projection_trace (W : Submodule L (Fin n → L)) :
    (projection W).trace = (finrank L W : L) := by
  rw [trace_space (projection_idem _),projection_space]

/-- The three equations encoding a sum of column spaces. -/
def joins {R : Type} [CommRing R] (P Q S X Y : Mat n R) : Prop :=
  S * P = P ∧ S * Q = Q ∧ S = P * X + Q * Y

theorem joins.trace {P Q S X Y : Mat n L} (h : joins P Q S X Y) :
    S.trace = (finrank L ↥(space P ⊔ space Q) : L) := by
  have hs : S * S = S := by
    conv => lhs; rhs; rw [h.2.2]
    rw [mul_add,← mul_assoc,← mul_assoc,h.1,h.2.1,← h.2.2]
  have hr : space S = space P ⊔ space Q := by
    unfold space
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [h.2.2,Matrix.mulVecLin_add,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
      rintro _ ⟨v,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    · have h₁ := congrArg Matrix.mulVecLin h.1
      rw [Matrix.mulVecLin_mul] at h₁
      exact h₁ ▸ LinearMap.range_comp_le_range _ _
    · have h₂ := congrArg Matrix.mulVecLin h.2.1
      rw [Matrix.mulVecLin_mul] at h₂
      exact h₂ ▸ LinearMap.range_comp_le_range _ _
  rw [trace_space hs,hr]

theorem projection_joins (P Q : Mat n L) :
    ∃ X Y, joins P Q (projection (space P ⊔ space Q)) X Y := by
  let f := P.mulVecLin.coprod Q.mulVecLin
  let S := projection (space P ⊔ space Q)
  have hr : space S ≤ LinearMap.range f := by
    unfold S
    rw [projection_space]
    exact (LinearMap.range_coprod P.mulVecLin Q.mulVecLin).symm.le
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  let a := S.mulVecLin.codRestrict (LinearMap.range f) (fun v => hr ⟨v,rfl⟩)
  let b := g.comp a
  let x := (LinearMap.fst L _ _).comp b
  let y := (LinearMap.snd L _ _).comp b
  refine ⟨LinearMap.toMatrix' x, LinearMap.toMatrix' y,
    projection_fixed _ P le_sup_left,projection_fixed _ Q le_sup_right,?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_add,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
  have hx : (LinearMap.toMatrix' x).mulVecLin = x := LinearMap.mulVecLin_toMatrix' _
  have hy : (LinearMap.toMatrix' y).mulVecLin = y := LinearMap.mulVecLin_toMatrix' _
  rw [hx,hy]
  apply LinearMap.ext
  intro v
  have hh : f.rangeRestrict (b v) = a v := DFunLike.congr_fun hg (a v)
  exact (congrArg Subtype.val hh).symm

end ThreePlane.Blocks
