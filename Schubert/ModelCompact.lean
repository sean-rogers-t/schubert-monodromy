module

public import Schubert.Represented
public import Schubert.ProductPoints
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section

/-! # Quasi-compactness from products of residue fields

For an affine open in the target, take one residue field for each
point of its preimage. The maps to the affine open combine into a
single map from the spectrum of their product. If the lifts can also
be combined over this map, the entire preimage is the continuous
image of an affine scheme.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The map from the spectrum of a factor into the spectrum of the product. -/
def factorPoint {J : Type u} (K : J → Type u) [∀ j, Field (K j)] (j : J) :
    Spec ↧(K j) ⟶ Spec ↧(∀ i, K i) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom K j))

private theorem affine_family {J : Type u} (K : J → Type u) [∀ j, Field (K j)]
    (R : CommRingCat.{u}) (f : ∀ j, Spec ↧(K j) ⟶ Spec R) :
    ∃ g : Spec ↧(∀ j, K j) ⟶ Spec R, ∀ j, factorPoint K j ≫ g = f j := by
  refine ⟨Spec.map (CommRingCat.ofHom (RingHom.pi fun j => (Spec.preimage (f j)).hom)), ?_⟩
  intro j
  rw [factorPoint, ← Spec.map_comp]
  exact Spec.map_preimage (f j)

/-- An extension property for families of field-valued points implies
quasi-compactness. The target need not be quasi-separated. -/
theorem quasiCompact_of_field_products (f : X ⟶ Y)
    (lift : ∀ {J : Type u} (K : J → Type u) [∀ j, Field (K j)]
      (x : ∀ j, Spec ↧(K j) ⟶ X) (y : Spec ↧(∀ j, K j) ⟶ Y),
      (∀ j, factorPoint K j ≫ y = x j ≫ f) →
      ∃ q : Spec ↧(∀ j, K j) ⟶ X, q ≫ f = y ∧ ∀ j, factorPoint K j ≫ q = x j) :
    QuasiCompact f := by
  apply quasiCompact_iff_forall_isAffineOpen.mpr
  intro U hU
  let J := ↥(f ⁻¹ᵁ U)
  let K : J → Type u := fun j => X.residueField j.val
  let kfield (j : J) : Field (K j) := inferInstanceAs (Field (X.residueField j.val))
  let x : ∀ j, Spec ↧(K j) ⟶ X := fun j => X.fromSpecResidueField j.val
  have sub (j : J) : Set.range (x j ≫ f) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨p,rfl⟩
    change f (X.fromSpecResidueField j.val p) ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact j.property
  obtain ⟨g,hg⟩ := affine_family K _ (fun j => IsOpenImmersion.lift hU.fromSpec (x j ≫ f) (sub j))
  obtain ⟨q,hq,hx⟩ := lift K x (g ≫ hU.fromSpec) (fun j => by
    rw [← Category.assoc,hg,IsOpenImmersion.lift_fac])
  have eq : Set.range q = (f ⁻¹ᵁ U : Set X) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      change f (q p) ∈ (U : Set Y)
      rw [← Scheme.Hom.comp_apply,hq,← hU.range_fromSpec]
      exact ⟨g p,rfl⟩
    · intro z hz
      let j : J := ⟨z,hz⟩
      let p : Spec ↧(K j) := IsLocalRing.closedPoint (K j)
      refine ⟨factorPoint K j p, ?_⟩
      rw [← Scheme.Hom.comp_apply,hx]
      exact X.fromSpecResidueField_apply j.val _
  exact eq ▸ isCompact_range q.continuous


namespace Model
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ} (D : Model α β c)

/-- Combine lifts of a family of field-valued inputs over any specified
point of the target over the product. The equality over the product ring
uses injectivity on input tuples. -/
theorem combine_lifts {J : Type u} (K : J → Type u) [∀ j, Field (K j)]
    (x : ∀ j, Spec ↧(K j) ⟶ D.X) (y : Spec ↧(∀ j, K j) ⟶ D.Y)
    (hy : ∀ j, factorPoint K j ≫ y = x j ≫ D.proj) :
    ∃ q : Spec ↧(∀ j, K j) ⟶ D.X, q ≫ D.proj = y ∧ ∀ j, factorPoint K j ≫ q = x j := by
  obtain ⟨t,ht⟩ := product_total K (fun j => D.source _ (x j))
  let q := (D.source ↧(∀ j, K j)).symm t
  have hq (j : J) : factorPoint K j ≫ q = x j := by
    apply (D.source _).injective
    rw [factorPoint,D.source_nat,show D.source _ q = t from Equiv.apply_symm_apply _ _]
    exact ht j
  refine ⟨q,?_,hq⟩
  apply (D.target _).injective
  apply product_inputs_ext K
  intro j
  let φ : CommRingCat.of (∀ j, K j) ⟶ CommRingCat.of (K j) := CommRingCat.ofHom (Pi.evalRingHom K j)
  change mapInputs φ.hom _ = mapInputs φ.hom _
  rw [← D.target_nat,← D.target_nat]
  exact congrArg (D.target _) (by
    change factorPoint K j ≫ q ≫ D.proj = factorPoint K j ≫ y
    rw [← Category.assoc,hq,hy])

/-- Quasi-compactness uses only the natural representing equivalences. -/
theorem quasiCompact : QuasiCompact D.proj :=
  quasiCompact_of_field_products _ (fun K _ x y h => D.combine_lifts K x y h)

end Model
end Schubert.Global
