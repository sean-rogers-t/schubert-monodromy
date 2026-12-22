module

public import Schubert.AtlasGrassmannian
public import Schubert.AffineTransitionBoundary

@[expose] public section

/-! # Identifying the gluing map in coordinates

The scheme gluing instructions define each overlap by the chart functor.
It is the principal open of the pivot determinant. On each affine test
of this overlap the transition of schemes acts by the normalized matrix
formula, with unit denominator. -/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory AlgebraicGeometry Module Descent

universe u

variable {R S : CommRingCat.{u}}

theorem range_basicOpen_iff (x : R) (a : Spec S ⟶ Spec R) :
    Set.range a ⊆ (PrimeSpectrum.basicOpen x).carrier ↔
      IsUnit ((Spec.preimage a) x) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective a
  erw [Spec.preimage_map,Set.range_subset_iff]
  change (∀ y : PrimeSpectrum S, φ.hom x ∉ y.asIdeal) ↔ IsUnit (φ.hom x)
  constructor
  · intro h
    by_contra bad
    have proper : Ideal.span {φ.hom x} ≠ ⊤ := fun e => bad (Ideal.span_singleton_eq_top.mp e)
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ proper
    exact h ⟨m,inferInstance⟩ (le (Ideal.subset_span (Set.mem_singleton _)))
  · exact fun hu y => Ideal.notMem_of_isUnit y.asIdeal hu

theorem range_test_ext {X : Scheme.{u}} (U V : X.Opens)
    (h : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X), Set.range a ⊆ U ↔ Set.range a ⊆ V) :
    U = V := by
  ext x
  let a := X.fromSpecResidueField x
  have hi (W : X.Opens) : Set.range a ⊆ W ↔ x ∈ W := by
    refine ⟨fun hx => hx ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply x _⟩,?_⟩
    rintro hx _ ⟨s,rfl⟩
    exact (Scheme.fromSpecResidueField_apply x s).symm ▸ hx
  exact (hi U).symm.trans ((h _ a).trans (hi V))

variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ} (p q : Fin n → α ⊕ β)

/-- The actual overlap used in gluing is a principal open. -/
theorem grass_overlap :
    (grass α β n).overlap p q = PrimeSpectrum.basicOpen (chartDelta p q) := by
  apply range_test_ext
  intro S a
  rw [(grass α β n).in_overlap a q]
  change (∃ b : Spec S ⟶ Spec (chartRing q), readChart q b = readChart p a) ↔
    Set.range a ⊆ (PrimeSpectrum.basicOpen (chartDelta p q)).carrier
  erw [← readChart_iff,range_basicOpen_iff,readChart,chart_overlap,delta_apply]
  rfl

theorem grassPoints_chart (a : Spec R ⟶ Spec (chartRing p)) :
    grassPoints α β n R (a ≫ (grass α β n).chart p) =
      mapPlane (Spec.preimage a).hom (chartPoint p) :=
  (grass α β n).matches_unique (grass_descent α β n)
    ((grass α β n).exists_family (grass_descent α β n) _).choose_spec.1
    ((grass α β n).matches_chart (i := p) a)

/-- The gluing arrow on an arbitrary affine test of the overlap. -/
theorem grass_transition (x : Spec R ⟶ ((grass α β n).overlap p q).toScheme) :
    let φ : chartRing p ⟶ R := Spec.preimage (x ≫ (grass α β n).inc p q)
    let ψ : chartRing q ⟶ R := Spec.preimage
      (x ≫ (grass α β n).transition p q ≫ (grass α β n).inc q p)
    IsUnit (φ (chartDelta p q)) ∧
      columns ψ = (pivotBlock q φ)⁻¹ * columns φ := by
  erw [(grass α β n).transition_inc]
  have h := (grass α β n).same_change p q R x
  change mapPlane (Spec.preimage (x ≫ (grass α β n).inc p q)).hom (chartPoint p) =
    mapPlane (Spec.preimage (x ≫ (grass α β n).changeChart p q)).hom (chartPoint q) at h
  refine ⟨?_,transition_formula h⟩
  erw [delta_apply]
  exact overlap_unit h

end Schubert.Atlas
