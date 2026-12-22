module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

@[expose] public section

/-!
# Testing openness on a subset of rational points

On each affine neighborhood of a rational point, ask for a regular
function that is nonzero there and whose basic open, among the
specified rational points, stays in the given subset.
-/

noncomputable section
namespace Schubert.PenScheme
open AlgebraicGeometry CategoryTheory IsLocalRing

variable {K : Type} [Field K] {Y : Scheme.{0}} (π : Y ⟶ Spec ↧K)

private theorem lift_affine {R : Type} [CommRing R] [Algebra K R]
    (j : Spec ↧R ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (x : Spec ↧K ⟶ Y) (hx : x ≫ π = 𝟙 _) (mem : x (closedPoint K) ∈ Set.range j) :
    ∃ φ : R →ₐ[K] K, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = x := by
  have sub : Set.range x ⊆ Set.range j := by
    rintro _ ⟨q,rfl⟩
    rw [Subsingleton.elim q (closedPoint K)]
    exact mem
  obtain ⟨f,hf⟩ := Spec.map_surjective (IsOpenImmersion.lift j x sub)
  have eq : Spec.map f ≫ j = x := by rw [hf,IsOpenImmersion.lift_fac]
  have comm : CommRingCat.ofHom (algebraMap K R) ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,← hj,← Category.assoc,eq,hx,Spec.map_id]
  let φ : R →ₐ[K] K :=
    { toRingHom := f.hom
      commutes' := fun c => congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of K => g.hom c) comm }
  exact ⟨φ,eq⟩

variable {T : Type} (x : T → (Spec ↧K ⟶ Y)) (sec : ∀ t, x t ≫ π = 𝟙 _)
    (U : Set T)
    (test : ∀ (R : Type) [CommRing R] [Algebra K R] (j : Spec ↧R ⟶ Y),
      j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      ∀ (φ : R →ₐ[K] K) (t : T), t ∈ U →
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = x t →
        ∃ r : R, φ r ≠ 0 ∧ ∀ (ψ : R →ₐ[K] K) (u : T), ψ r ≠ 0 →
          Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = x u → u ∈ U)

include sec test

private theorem affine_nhds (t : T) (ht : t ∈ U) :
    ∃ V : Y.Opens, x t (closedPoint K) ∈ V ∧ ∀ u, x u (closedPoint K) ∈ V → u ∈ U := by
  obtain ⟨A,j,hj,mem,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x:=x t (closedPoint K)) (U:=⊤) trivial
  obtain ⟨b,hb⟩ := Spec.map_surjective (j ≫ π)
  let : Algebra K A := b.hom.toAlgebra
  have comm : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K A)) := hb.symm
  obtain ⟨φ,eq⟩ := lift_affine π j comm (x t) (sec t) mem
  obtain ⟨r,hr,good⟩ := test A j comm φ t ht eq
  let W : (Spec A).Opens := PrimeSpectrum.basicOpen r
  refine ⟨⟨j '' W,j.isOpenEmbedding.isOpenMap _ W.isOpen⟩,?_,?_⟩
  · refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) (closedPoint K),
      fun bad => bad (isUnit_iff_ne_zero.mpr hr),?_⟩
    exact congrArg (fun g : Spec ↧K ⟶ Y => g (closedPoint K)) eq
  rintro u ⟨w,hw,ew⟩
  obtain ⟨ψ,eq'⟩ := lift_affine π j comm (x u) (sec u) ⟨w,ew⟩
  have hw' : Spec.map (CommRingCat.ofHom ψ.toRingHom) (closedPoint K) = w :=
    j.isOpenEmbedding.injective
      ((congrArg (fun g : Spec ↧K ⟶ Y => g (closedPoint K)) eq').trans ew.symm)
  rw [← hw'] at hw
  exact good ψ u (fun hz => hw (show ¬ IsUnit (ψ r) from by simp [hz])) eq'

theorem open_by_affines :
    ∃ V : Y.Opens, U = (fun t => x t (closedPoint K)) ⁻¹' (V : Set _) := by
  choose V mem good using fun t : U => affine_nhds π x sec U test t.val t.property
  refine ⟨⟨⋃ t, (V t : Set Y),isOpen_iUnion (fun t => (V t).isOpen)⟩,Set.ext fun t => ?_⟩
  change t ∈ U ↔ x t (closedPoint K) ∈ ⋃ s : U, (V s : Set Y)
  rw [Set.mem_iUnion]
  exact ⟨fun h => ⟨⟨t,h⟩,mem _⟩,fun h => h.elim fun s hs => good s t hs⟩

end Schubert.PenScheme
