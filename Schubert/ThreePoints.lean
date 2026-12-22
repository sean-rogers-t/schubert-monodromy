module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

@[expose] public section

/-!
# Separating two images by one element of a local source

An affine neighborhood of the image of the closed point contains
the entire image. The chosen element is pulled back from that one
neighborhood, so its vanishing excludes *every* point above the
first image, even if the morphism has many points in that fiber.
-/

namespace Schubert.ThreePoints
open AlgebraicGeometry CategoryTheory

universe u
variable {R : Type u} [CommRing R]

private theorem affine {A : CommRingCat.{u}} (f : Spec ↧R ⟶ Spec A)
    (η π : PrimeSpectrum R) (spec : η ⤳ π) (diff : f η ≠ f π) :
    ∃ r : R, r ∉ η.asIdeal ∧ r ∈ π.asIdeal ∧
      ∀ x : PrimeSpectrum R, r ∈ x.asIdeal → f x ≠ f η := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let a := PrimeSpectrum.comap φ.hom η
  let b := PrimeSpectrum.comap φ.hom π
  have ab : a ≤ b := (PrimeSpectrum.le_iff_specializes a b).mpr
    (spec.map (Spec.map φ).continuous)
  have h : ¬ b.asIdeal ≤ a.asIdeal := fun h => diff (le_antisymm (α := PrimeSpectrum A) ab h)
  obtain ⟨s,hb,ha⟩ := Set.not_subset.mp (show ¬ (b.asIdeal : Set A) ⊆ a.asIdeal from h)
  refine ⟨φ.hom s,ha,hb,fun x hx he => ?_⟩
  apply ha
  change s ∈ (PrimeSpectrum.comap φ.hom η).asIdeal
  change PrimeSpectrum.comap φ.hom x = PrimeSpectrum.comap φ.hom η at he
  rw [← he]
  exact hx

/-- If two comparable points of a local spectrum have different images,
a principal vanishing locus through the specialization can be chosen to
miss the entire fiber over the generalization. -/
theorem separate [IsLocalRing R] {Y : Scheme.{u}}
    (g : Spec ↧R ⟶ Y) (η π : PrimeSpectrum R) (spec : η ⤳ π) (diff : g η ≠ g π) :
    ∃ r : R, r ∉ η.asIdeal ∧ r ∈ π.asIdeal ∧
      ∀ x : PrimeSpectrum R, r ∈ x.asIdeal → g x ≠ g η := by
  obtain ⟨A,j,hj,hmem,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := g (IsLocalRing.closedPoint R)) (U := ⊤) trivial
  have sub : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      (IsOpenImmersion.isOpen_range j) hmem
  let f := IsOpenImmersion.lift j g sub
  have fac (x : PrimeSpectrum R) : j (f x) = g x :=
    congrArg (fun f : Spec ↧R ⟶ Y => f x) (IsOpenImmersion.lift_fac j g sub)
  have h : f η ≠ f π := by
    intro eq
    exact diff ((fac η).symm.trans ((congrArg j eq).trans (fac π)))
  obtain ⟨r,hr,hπ,he⟩ := affine f η π spec h
  refine ⟨r,hr,hπ,fun x hx eq => he x hx (j.isOpenEmbedding.injective ?_)⟩
  exact (fac x).trans (eq.trans (fac η).symm)

end Schubert.ThreePoints
