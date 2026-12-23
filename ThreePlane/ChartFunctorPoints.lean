module

public import ThreePlane.Affine

/-!
# Algebra points of the unreduced polynomial chart

Specialization of the universal array and descent through the defining
ideal are inverse operations. This works over all commutative algebras
and is compatible with every homomorphism between them.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {L V I J τ : Type*} [Field L] [AddCommGroup V] [Module L V] {H : Submodule L V}
    {A B : Type*} [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]

/-- Apply a homomorphism of coefficient algebras to the array entries. -/
def mapArray (f : A →ₐ[L] B) (M : Dual L V →ₗ[L] H →ₗ[L] A) :
    Dual L V →ₗ[L] H →ₗ[L] B :=
  M.compr₂ f.toLinearMap

@[simp] theorem mapArray_apply (f : A →ₐ[L] B) (M : Dual L V →ₗ[L] H →ₗ[L] A) (φ x) :
    mapArray f M φ x = f (M φ x) := rfl

theorem Relations.map {p : End L V} {U : τ → Submodule L V} {r : τ → ℕ}
    {M : Dual L V →ₗ[L] H →ₗ[L] A} (h : Relations p U r M) (f : A →ₐ[L] B) :
    Relations p U r (mapArray f M) := by
  constructor
  · intro φ x
    rw [mapArray_apply, h.1, f.commutes]
  intro i φ hφ x
  have hd := congrArg f (h.2 i φ hφ x)
  rw [f.map_det, map_zero] at hd
  exact hd

variable (b : Basis I L (Dual L V)) (c : Basis J L H)
    (p : End L V) (U : τ → Submodule L V) (r : τ → ℕ)

/-- The universal entries determine every algebra map out of the chart. -/
theorem point_ext {f g : RingOf b c p U r →ₐ[L] A}
    (h : ∀ φ x, f (universal b c p U r φ x) = g (universal b c p U r φ x)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  rw [← coords_basis b c]
  exact h (b i) (c j)

/-- Points of the quotient algebra correspond to arrays satisfying the
normalization and determinantal relations, over any commutative algebra. -/
def pointsEquiv (A : Type*) [CommRing A] [Algebra L A] :
    (RingOf b c p U r →ₐ[L] A) ≃
      {M : Dual L V →ₗ[L] H →ₗ[L] A // Relations p U r M} where
  toFun f := ⟨_, (universal_relations b c p U r).map f⟩
  invFun M := descend b c p U r M.property
  left_inv f := by
    apply point_ext b c p U r
    intro φ x
    exact descend_apply b c p U r ((universal_relations b c p U r).map f) φ x
  right_inv M := by
    apply Subtype.ext
    exact LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ descend_apply b c p U r M.property φ x

theorem pointsEquiv_apply (f : RingOf b c p U r →ₐ[L] A) (φ x) :
    (pointsEquiv b c p U r A f).val φ x = f (universal b c p U r φ x) := rfl

/-- Naturality of the point identification, including maps to or from
algebras with nilpotents. -/
theorem pointsEquiv_natural (f : RingOf b c p U r →ₐ[L] A) (g : A →ₐ[L] B) :
    (pointsEquiv b c p U r B (g.comp f)).val =
      mapArray g (pointsEquiv b c p U r A f).val := rfl

theorem descend_map {M : Dual L V →ₗ[L] H →ₗ[L] A}
    (h : Relations p U r M) (f : A →ₐ[L] B) :
    descend b c p U r (h.map f) = f.comp (descend b c p U r h) := by
  apply point_ext b c p U r
  intro φ x
  rw [descend_apply, AlgHom.comp_apply, descend_apply, mapArray_apply]

end ThreePlane.Affine
