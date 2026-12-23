module

public import ThreeCover.Lengths
public import ThreeCover.CommonChart

/-!
# Field-valued points of a common Schubert graph chart

When every solution is transverse to the kernel of the chosen retraction,
the field-valued points of the single chart ring correspond bijectively
to all solution planes. The correspondence works over any field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame.Solution

open Module Affine

variable {L ι : Type*} [Field L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
    {H : Submodule L (Fin n → L)}

/-- Over an infinite field a finite solution set admits a common chart. -/
theorem common_retraction_of_finite [Infinite L] (h : Solution g a m H)
    (hf : (solutions g a m).Finite) :
    ∃ B : Retraction H, ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker B.p) :=
  exists_common_retraction hf h fun _ hp ↦ hp.1.trans h.1.symm

variable (h : Solution g a m H) (B : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker B.p))

/-- Restriction of the projection to any solution is an isomorphism,
so its inverse gives the unique normalized columns of the plane. -/
def commonSection (P : ↥(solutions g a m)) : SectionAt B.toPlane P.val :=
  sectionAt B.toPlane P.val (P.property.1.trans h.1.symm) (by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (hl _ P.property) _ (P.val.sub_mem x.property y.property)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy)

/-- Evaluation on a solution as a point of the common affine chart. -/
def planePoint (P : ↥(solutions g a m)) : ringAt B g a m →ₐ[L] L :=
  B.section.atPlane (h.commonSection B hl P) (finBasis L (Dual L (Fin n → L)))
    (finBasis L H) (subspaces g a m) (bound k)
    (show Solution g a m P.val from P.property).rank_bound

theorem planePoint_apply (P : ↥(solutions g a m)) (φ : Dual L (Fin n → L)) (x : H) :
    h.planePoint B hl P (universal (finBasis L (Dual L (Fin n → L))) (finBasis L H)
      B.p (subspaces g a m) (bound k) φ x) = φ ((h.commonSection B hl P).proj x) :=
  B.section.atPlane_apply (h.commonSection B hl P) _ _ _ _
    (show Solution g a m P.val from P.property).rank_bound φ x

/-- Equality of the values of the universal entries forces equality of
the two projected planes. -/
theorem planePoint_injective : Function.Injective (h.planePoint B hl) := by
  intro P Q he
  have hp : Solution g a m P.val := P.property
  have hq : Solution g a m Q.val := Q.property
  have hle : P.val ≤ Q.val :=
    B.section.atPlane_le (h.commonSection B hl P)
      (finBasis L (Dual L (Fin n → L))) (finBasis L H) (subspaces g a m) (bound k)
      (h.commonSection B hl Q) hp.rank_bound hq.rank_bound he
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_le hle (hq.1.trans hp.1.symm).le)

/-- Recover the image of the column map from a point. The normalized lift
in the common chart agrees with these very columns. -/
theorem planePoint_surjective : Function.Surjective (h.planePoint B hl) := by
  intro π
  let b := finBasis L (Dual L (Fin n → L))
  let c := finBasis L H
  let U := subspaces g a m
  let r := bound (ι := ι) k
  obtain ⟨T, hT, ht⟩ := point_columns b c B U r h.rank_bound π
  have hk : finrank L (H.map T) = k := (toSection B hT).inv.finrank_eq.symm.trans h.1
  have hr := plane_rank b c B U r π ht
  have hp : Solution g a m (H.map T) := by
    refine ⟨hk, ?_⟩
    intro i j
    have hs : finrank L ((H.map T).map (steps g a m i j).mkQ) ≤ k - (j.val + 1) := hr (i, j)
    have he := residue_rank (H.map T) (steps g a m i j)
    omega
  let P : ↥(solutions g a m) := ⟨H.map T, hp⟩
  refine ⟨P, ?_⟩
  apply point_ext b c B.p U r
  intro φ x
  have hm : T x ∈ P.val := Submodule.mem_map.mpr ⟨x, x.property, rfl⟩
  let y : P.val := ⟨T x, hm⟩
  have he : B.toPlane x = B.toPlane y := Subtype.ext ((B.fixes _ x.property).trans (hT x).symm)
  refine (h.planePoint_apply B hl P φ x).trans (Eq.trans ?_ (ht φ x).symm)
  rw [SectionAt.proj_apply, he, SectionAt.left]

/-- All field-valued solutions, counted without multiplicities, correspond
to the field-valued points of the same unreduced coordinate ring. -/
def pointsEquiv : (ringAt B g a m →ₐ[L] L) ≃ ↥(solutions g a m) :=
  (Equiv.ofBijective (h.planePoint B hl)
    ⟨h.planePoint_injective B hl, h.planePoint_surjective B hl⟩).symm

theorem pointsEquiv_symm (P : ↥(solutions g a m)) :
    (h.pointsEquiv B hl).symm P = h.planePoint B hl P := rfl

/-- The augmentation at the center labels the distinguished solution. -/
theorem pointsEquiv_pointAt : h.pointsEquiv B hl (h.pointAt B) = ⟨H, h⟩ := by
  apply (h.pointsEquiv B hl).symm.injective
  rw [Equiv.symm_apply_apply, pointsEquiv_symm]
  apply point_ext
  intro φ x
  refine ((h.chartAt B).residue φ x).trans (Eq.trans ?_
    (h.planePoint_apply B hl ⟨H, h⟩ φ x).symm)
  exact congrArg φ ((h.commonSection B hl ⟨H, h⟩).proj_self x).symm

end ThreePlane.Frame.Solution
