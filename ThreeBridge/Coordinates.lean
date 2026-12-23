module

public import ThreePlane.ChartFunctor
public import ThreeCover.Total

/-!
# Coordinates for arbitrary subspaces before restricting to a graph open

Coordinates are taken in the two bases of H and ker p. No projection
hypothesis is imposed on the subspaces in these coordinates.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L V I J S τ : Type*} [Field L] [AddCommGroup V] [Module L V]
    {H : Submodule L V} {A B : Type*} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Fintype J] [Fintype S]
    (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)

def synth : ((J ⊕ S) → L) →ₗ[L] V :=
  H.subtype.comp (c.equivFun.symm.toLinearMap.comp (front J S L)) +
    p.p.ker.subtype.comp (q.equivFun.symm.toLinearMap.comp (LinearMap.funLeft L L Sum.inr))

theorem synth_apply (z : J ⊕ S → L) : synth p q c z =
    (c.equivFun.symm (front J S L z) : V) + (q.equivFun.symm (z ∘ Sum.inr) : V) := rfl

theorem proj_synth (z : J ⊕ S → L) :
    p.p (synth p q c z) = (c.equivFun.symm (front J S L z) : V) := by
  rw [synth_apply, map_add, p.fixes _ (Submodule.coe_mem _),
    LinearMap.mem_ker.mp (q.equivFun.symm (z ∘ Sum.inr)).property, add_zero]

theorem synth_inj : Function.Injective (synth p q c) := by
  intro x y h
  have a := congrArg p.p h
  rw [proj_synth, proj_synth] at a
  have ha := c.equivFun.symm.injective (Subtype.ext a)
  rw [synth_apply, synth_apply, ha] at h
  have hb := q.equivFun.symm.injective (Subtype.ext (add_left_cancel h))
  funext i
  cases i with
  | inl j => exact congrFun ha j
  | inr s => exact congrFun hb s

theorem synth_surj : Function.Surjective (synth p q c) := by
  intro x
  refine ⟨Sum.elim (c.equivFun (p.toPlane x)) (q.equivFun (p.off x)), ?_⟩
  change (c.equivFun.symm (c.equivFun (p.toPlane x)) : V) +
    (q.equivFun.symm (q.equivFun (p.off x)) : V) = x
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, Retraction.off_apply]
  change p.p x + (x - p.p x) = x
  abel

/-- The base change of a constant linear functional. -/
def read (φ : Dual L V) (A : Type*) [CommRing A] [Algebra L A] :
    ((J ⊕ S) → A) →ₗ[A] A :=
  (∑ j, algebraMap L A (φ (c j)) • (LinearMap.proj (Sum.inl j) : ((J ⊕ S) → A) →ₗ[A] A)) +
    ∑ s, algebraMap L A (φ (q s)) • (LinearMap.proj (Sum.inr s) : ((J ⊕ S) → A) →ₗ[A] A)

theorem read_apply (φ : Dual L V) (x : J ⊕ S → A) :
    read p q c φ A x = (∑ j, algebraMap L A (φ (c j)) * x (.inl j)) +
      ∑ s, algebraMap L A (φ (q s)) * x (.inr s) := by
  simp [read, LinearMap.sum_apply, Algebra.smul_def]

theorem read_map (φ : Dual L V) (x : J ⊕ S → A) (f : A →ₐ[L] B) :
    read p q c φ B (f ∘ x) = f (read p q c φ A x) := by
  simp [read_apply, map_sum, f.commutes]

theorem read_field (φ : Dual L V) (x : J ⊕ S → L) :
    read p q c φ L x = φ (synth p q c x) := by
  rw [read_apply, synth_apply, Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
  simp [map_sum, mul_comm, front]

theorem read_column [DecidableEq J] (φ : Dual L V) (Y : Matrix S J A) (j : J) :
    read p q c φ A ((graphColumns Y).col j) =
      ((graphEquiv p q c A).symm Y).val φ (c j) := by
  rw [read_apply, graphEquiv_symm_apply]
  simp [graphColumns, Matrix.one_apply]

end ThreePlane.Bridge
