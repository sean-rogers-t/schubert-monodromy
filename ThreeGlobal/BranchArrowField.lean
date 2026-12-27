module

public import ThreeGlobal.ScaledInfinity
public import ThreeGlobal.Fixed
public import ThreeGlobal.MovingField
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Affine branch generation in a larger algebraically closed field

Restriction to the relative algebraic closure detects inertia. Extend each
inertia element from there by fixing a transcendence basis. This suffices
for simultaneous interpolation on any finite set of algebraic elements.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Place ThreePlane.Trait MvPolynomial AlgebraicGeometry CategoryTheory

namespace Branch

variable {F E L R : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] [CommRing R]


/-- Extend an automorphism of an intermediate field over the ambient
algebraically closed field, without an algebraicity assumption on the latter. -/
theorem extend [Algebra E L] [IsScalarTower F E L] [IsAlgClosed L] (σ : E ≃ₐ[F] E) :
    ∃ τ : L ≃ₐ[F] L, ∀ x : E, τ (algebraMap E L x) = algebraMap E L (σ x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E L
  let S := Algebra.adjoin E (Set.range ((↑) : s → L))
  let a : MvPolynomial s E ≃ₐ[E] S := hs.1.aevalEquiv
  let e : S ≃+* S := (a.symm.toRingEquiv.trans (mapEquiv s σ.toRingEquiv)).trans a.toRingEquiv
  have he (x : E) : e (algebraMap E S x) = algebraMap E S (σ x) := by
    change a (mapEquiv s σ.toRingEquiv (a.symm (algebraMap E S x))) = _
    rw [a.symm.commutes]
    change a (MvPolynomial.map σ.toRingEquiv.toRingHom (C x)) = _
    rw [map_C]
    exact a.commutes (σ x)
  have : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let u := IsAlgClosure.equivOfEquiv L L e
  have hu (x : E) : u (algebraMap E L x) = algebraMap E L (σ x) := by
    have h := IsAlgClosure.equivOfEquiv_algebraMap L L e (algebraMap E S x)
    rw [he] at h
    exact h
  refine ⟨AlgEquiv.ofCommutes u (fun c => ?_), hu⟩
  rw [IsScalarTower.algebraMap_apply F E L, hu, σ.commutes]

/-- Integral elements in the overfield are already in the relative
algebraic closure, with unchanged integrality. -/
private theorem integral_equiv [Algebra R F] [Algebra R E] [Algebra R L]
    [IsScalarTower R F E] [IsScalarTower R F L] (i : E →ₐ[F] L)
    (he : ∀ x : L, IsAlgebraic F x → ∃ y, i y = x) :
    Function.Bijective (i.restrictScalars R).mapIntegralClosure := by
  refine ⟨fun x y h => Subtype.ext (i.injective (congrArg Subtype.val h)), fun x => ?_⟩
  have hx : IsIntegral R (x : L) := x.property
  obtain ⟨y, hy⟩ := he x (IsIntegral.tower_top (A := F) hx).isAlgebraic
  have hi : IsIntegral R y := by
    apply (isIntegral_algHom_iff (i.restrictScalars R) i.injective).mp
    exact hy.symm ▸ hx
  exact ⟨⟨y, hi⟩, Subtype.ext hy⟩

private theorem transfer [Algebra R F] [Algebra R E] [Algebra R L]
    [IsScalarTower R F E] [IsScalarTower R F L] (i : E →ₐ[F] L)
    (he : ∀ x : L, IsAlgebraic F x → ∃ y, i y = x)
    {Ω : Type} [Field Ω] [Algebra R Ω] (ψ : integralClosure R E →ₐ[R] Ω)
    {σ : E ≃ₐ[F] E} {τ : L ≃ₐ[F] L} (hs : Inertial ψ σ) (ht : ∀ x, τ (i x) = i (σ x)) :
    ∃ φ : integralClosure R L →ₐ[R] Ω, Inertial φ τ := by
  let b := AlgEquiv.ofBijective (i.restrictScalars R).mapIntegralClosure (integral_equiv i he)
  refine ⟨ψ.comp b.symm.toAlgHom, fun x y eq => ?_⟩
  obtain ⟨u, rfl⟩ := b.surjective x
  obtain ⟨v, rfl⟩ := b.surjective y
  change ψ (b.symm (b v)) = ψ (b.symm (b u))
  rw [b.symm_apply_apply, b.symm_apply_apply]
  exact hs u v (i.injective (eq.trans (ht _)))

/-- An extension of a divisorial inertia element across the relative
algebraic closure is still divisorial inertia at the same place. -/
theorem divisorial_transfer [Algebra R F] [Algebra R E] [Algebra R L]
    [IsScalarTower R F E] [IsScalarTower R F L] (i : E →ₐ[F] L)
    (he : ∀ x : L, IsAlgebraic F x → ∃ y, i y = x)
    {σ : E ≃ₐ[F] E} {τ : L ≃ₐ[F] L} (hs : σ ∈ divisorialInertia R F E)
    (ht : ∀ x, τ (i x) = i (σ x)) : τ ∈ divisorialInertia R F L := by
  obtain ⟨b, hb, _, _, _, _, ep, Ω, _, _, _, _, _, ψ, hψ⟩ := hs
  let : Algebra (Ring b) L := (i.toRingHom.comp (algebraMap (Ring b) E)).toAlgebra
  have : IsScalarTower (Ring b) F L := IsScalarTower.of_algebraMap_eq fun z => by
    change i (algebraMap (Ring b) E z) = _
    rw [IsScalarTower.algebraMap_apply (Ring b) F E, i.commutes]
  obtain ⟨φ, hφ⟩ := transfer i he ψ hψ ht
  refine ⟨b, hb, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ⟩
  have eq : algebraMap R L = i.toRingHom.comp (algebraMap R E) :=
    RingHom.ext fun x => ((i.restrictScalars R).commutes x).symm
  rw [eq, CommRingCat.ofHom_comp, Spec.map_comp, ← ep]
  unfold point
  change Spec.map (CommRingCat.ofHom (algebraMap (Ring b) E) ≫ CommRingCat.ofHom i.toRingHom) ≫
    _ = _ ≫ _ ≫ _
  rw [Spec.map_comp, Category.assoc]

variable [Algebra R F] [Algebra R L] [IsScalarTower R F L] [IsAlgClosed L]

theorem interpolate_algebraic (hd : DenseInertia R F (algebraicClosure F L))
    (s : Set L) (hs : s.Finite) (ha : ∀ x ∈ s, IsAlgebraic F x) (τ : L ≃ₐ[F] L) :
    ∃ u ∈ Subgroup.closure (divisorialInertia R F L), ∀ x ∈ s, u x = τ x := by
  let A := algebraicClosure F L
  let ρ : (L ≃ₐ[F] L) →* (A ≃ₐ[F] A) := AlgEquiv.restrictNormalHom A
  have res (σ : L ≃ₐ[F] L) (z : A) : (ρ σ z : L) = σ z :=
    AlgEquiv.restrictNormalHom_apply A σ z
  have le : Subgroup.closure (divisorialInertia R F A) ≤
      (Subgroup.closure (divisorialInertia R F L)).map ρ := by
    apply (Subgroup.closure_le _).mpr
    intro σ hσ
    obtain ⟨u, hu⟩ := extend (L := L) σ
    refine ⟨u, Subgroup.subset_closure (divisorial_transfer A.val ?_ hσ hu), ?_⟩
    · exact fun x h => ⟨⟨x, mem_algebraicClosure_iff.mpr h⟩, rfl⟩
    exact AlgEquiv.ext fun z => Subtype.ext ((res u z).trans (hu z))
  obtain ⟨σ, hσ, eh⟩ := hd (Subtype.val ⁻¹' s) (hs.preimage Subtype.val_injective.injOn) (ρ τ)
  obtain ⟨u, hu, eu⟩ := le hσ
  refine ⟨u, hu, fun x hx => ?_⟩
  let z : A := ⟨x, mem_algebraicClosure_iff.mpr (ha x hx)⟩
  exact (res u z).symm.trans ((congrArg Subtype.val
    ((DFunLike.congr_fun eu z).trans (eh z hx))).trans (res τ z))

end Branch

end ThreePlane.Exchange
