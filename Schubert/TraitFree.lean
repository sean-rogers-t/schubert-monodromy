module

public import Schubert.TraitFreeBase
public import Schubert.TraitCount

@[expose] public section

/-!
# Spreading a free finite chart from a base DVR

A finite algebra pulled back to the stalk at a divisorial point is free
over the DVR by torsion-freeness. The free locus on the affine base is
open. This gives a whole neighborhood on which every stalk pullback
has a finite free algebra. It includes points outside the étale locus.
-/

noncomputable section
namespace Schubert.Trait
open CategoryTheory AlgebraicGeometry TensorProduct

universe u
variable {X Y : Scheme.{u}} {A S : Type u} [CommRing A] [CommRing S]
    (f : X ⟶ Y)

def FreeAt (b : Y) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
    Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ Nonempty (Chart f b S)

section Affine
variable (j : Spec ↧A ⟶ Y) [IsOpenImmersion j] [Algebra A S] [Module.Finite A S]
    (g : Spec ↧S ⟶ X)
    (sq : IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap A S))) f j)

include sq

theorem free_chart_of_mem (t : PrimeSpectrum A) (h : t ∈ Module.freeLocus A S) :
    FreeAt f (j t) := by
  obtain ⟨alg,loc,fac⟩ := affine_stalk j t
  let R := Ring (j t)
  have free : Module.Free R (R ⊗[A] S) :=
    (Module.mem_freeLocus_iff_tensor t R).mp h
  exact ⟨R ⊗[A] S,inferInstance,inferInstance,inferInstance,free,
    chart_tensor f j g sq t fac⟩

theorem mem_free_of_dvr [IsIntegral X] [Surjective f] (t : PrimeSpectrum A)
    [IsDomain (Ring (j t))] [IsDiscreteValuationRing (Ring (j t))] :
    t ∈ Module.freeLocus A S := by
  obtain ⟨alg,loc,fac⟩ := affine_stalk j t
  let R := Ring (j t)
  obtain ⟨C⟩ := chart_tensor f j g sq t fac
  have domain := C.domain
  have faith := C.faithful
  have : Module.IsTorsionFree R (R ⊗[A] S) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact (Module.mem_freeLocus_iff_tensor t R).mpr Module.free_of_finite_type_torsion_free'

end Affine

theorem free_near [IsIntegral X] [Surjective f] [IsProper f] [IsLocallyNoetherian Y]
    (b : Y) [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
    (hb : b ∈ ProperOpen.finiteOpen f) :
    ∃ V : Y.Opens, b ∈ V ∧ ∀ y ∈ V, FreeAt f y := by
  obtain ⟨A,j,hj,⟨t,rfl⟩,sub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x:=b) (U:=ProperOpen.finiteOpen f) hb
  obtain ⟨S,_,alg,fin,g,sq⟩ := finite_chart f j sub
  have := isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  have fp : Module.FinitePresentation A S := Module.finitePresentation_of_finite A S
  let W : Set (Spec A) := Module.freeLocus A S
  have hw : IsOpen W := Module.isOpen_freeLocus
  refine ⟨⟨j '' W,j.isOpenEmbedding.isOpenMap _ hw⟩,⟨t,mem_free_of_dvr f j g sq t,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact free_chart_of_mem f j g sq x hx

end Schubert.Trait
