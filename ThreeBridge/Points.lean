module

public import ThreeBridge.Monodromy

/-!
# The permutation action directly on scheme points

By definition this action precomposes a morphism into the incidence with
Spec of a field automorphism. Equivariance of the passage to unmarked
solution planes is then proved as a theorem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open AlgebraicGeometry CategoryTheory Equiv Cover MvPolynomial

section Action

variable {R E : Type} [CommRing R] [Field E] [Algebra R E]
    (F : Type) [Field F] [Algebra R F] [Algebra F E] [IsScalarTower R F E]
    {Z : Scheme.{0}} (f : Z ⟶ Spec ↧R)

abbrev GeoPoints (f : Z ⟶ Spec ↧R) (E : Type) [Field E] [Algebra R E] :=
  Above f (Spec.map (CommRingCat.ofHom (algebraMap R E)))

def shift (σ : E ≃ₐ[F] E) (x : GeoPoints f E) : GeoPoints f E := by
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val, ?_⟩
  have he : σ.toRingHom.comp (algebraMap R E) = algebraMap R E := by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R F E]
    exact σ.commutes _
  rw [Category.assoc, x.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,he]

theorem shift_one (x : GeoPoints f E) : shift F f (1 : E ≃ₐ[F] E) x = x := by
  apply Subtype.ext
  change Spec.map (𝟙 (CommRingCat.of E)) ≫ x.val = _
  rw [Spec.map_id, Category.id_comp]

theorem shift_mul (σ τ : E ≃ₐ[F] E) (x : GeoPoints f E) :
    shift F f (σ * τ) x = shift F f σ (shift F f τ x) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (σ.toRingHom.comp τ.toRingHom)) ≫ x.val = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rfl

def schemeAction (E : Type) [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E] :
    (E ≃ₐ[F] E) →* Perm (GeoPoints f E) where
  toFun σ :=
    { toFun := shift F f σ
      invFun := shift F f σ⁻¹
      left_inv := fun x => by rw [← shift_mul, inv_mul_cancel, shift_one]
      right_inv := fun x => by rw [← shift_mul, mul_inv_cancel, shift_one] }
  map_one' := Perm.ext (shift_one F f)
  map_mul' σ τ := Perm.ext (shift_mul F f σ τ)

end Action

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {k n m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

abbrev incidenceAction (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  schemeAction (CellField K ι n) (schubertMap K n m a)
    (AlgebraicClosure (CellField K ι n))


theorem equivariant_lifts {R E : Type} [CommRing R] [Field E] [Algebra R E]
    (F : Type) [Field F] [Algebra R F] [Algebra F E] [IsScalarTower R F E] [IsAlgClosed E]
    {M : ArrayRows ι k n R} {g : ι → Frame E (Fin n)}
    (hy : AtFlags M (Spec.map (CommRingCat.ofHom (algebraMap R E))) g a m)
    (hn : n = k + m) (hg : FixedEntries F g)
    (σ : E ≃ₐ[F] E) (y : GeoPoints (projection M m) E) :
    fieldLifts hy hn (schemeAction F (projection M m) E σ y) =
      solutionAction a m hg σ (fieldLifts hy hn y) := by
  apply Subtype.ext
  rw [fieldLifts_apply, solutionAction_apply, fieldLifts_apply]
  change underlying M m (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.val) = _
  rw [underlying_map, conjugatePlane_eq_fieldImage]
  rfl

end ThreePlane.Bridge
