module

public import Schubert.WitnessLocal
public import Schubert.WitnessSections
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

/-! # Local lifts imply the algebraic étale criterion at a rational point

For an affine morphism over a field K, localize the source at the
kernel of a K-valued point. The residue map of that local ring is a
local augmentation over K. Test the lifting theorem with the local ring
itself downstairs. Sections of its square-zero extensions detect formal
étaleness and recover a principal étale neighborhood.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory

universe u
variable {T A K : Type u} [CommRing T] [CommRing A] [Field K] [Algebra T A]
    (ξ : A →+* K) [hξ : (RingHom.ker ξ).IsPrime]

theorem residue_lift :
    ∃ σ : Localization.AtPrime (RingHom.ker ξ) →+* K,
      (∀ x, σ (algebraMap A _ x) = ξ x) ∧ (∀ t, σ t ≠ 0 → IsUnit t) := by
  let P := RingHom.ker ξ
  let L := Localization.AtPrime P
  have unit (y : P.primeCompl) : IsUnit (ξ y) := isUnit_iff_ne_zero.mpr y.property
  let σ : L →+* K := IsLocalization.lift unit
  have he (x : A) : σ (algebraMap A L x) = ξ x := IsLocalization.lift_eq unit x
  refine ⟨σ,he,?_⟩
  intro t ht
  obtain ⟨⟨x,y⟩,hxy⟩ := IsLocalization.surj P.primeCompl t
  apply isUnit_of_mul_isUnit_left (y := algebraMap A L y)
  rw [hxy,IsLocalization.AtPrime.isUnit_to_map_iff L P]
  have h := congrArg σ hxy
  rw [map_mul,he,he] at h
  change ξ x ≠ 0
  rw [← h]
  exact mul_ne_zero ht (unit y).ne_zero

/-- The section argument uses arbitrary local residue rings. -/
theorem etaleAt_of_local_lifts (base : K →+* T)
    (hx : ∀ r, ξ (algebraMap T A (base r)) = r)
    (lifts : LocalLiftsAt (Spec.map (CommRingCat.ofHom (algebraMap T A)))
      (Spec.map (CommRingCat.ofHom ξ))) :
    Algebra.IsEtaleAt T (RingHom.ker ξ) := by
  apply etaleAt_of_lift
  intro C _ _ π onto nil
  let L := Localization.AtPrime (RingHom.ker ξ)
  let : Algebra K L := ((algebraMap T L).comp base).toAlgebra
  let : Algebra K C := ((algebraMap T C).comp base).toAlgebra
  obtain ⟨σ,hσ,hunit⟩ := residue_lift ξ
  let κ : L →ₐ[K] K := { σ with
    commutes' := by
      intro r
      change σ (algebraMap T L (base r)) = r
      rw [IsScalarTower.algebraMap_apply T A L,hσ,hx] }
  let φ : C →ₐ[K] L := { π.toRingHom with
    commutes' := fun r => π.commutes (base r) }
  let U := Spec.map (CommRingCat.ofHom (algebraMap A L))
  let Y := Spec.map (CommRingCat.ofHom (algebraMap T C))
  have center : Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ U = Spec.map (CommRingCat.ofHom ξ) := by
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext hσ)
  have square : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y =
      U ≫ Spec.map (CommRingCat.ofHom (algebraMap T A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun t =>
      (π.commutes t).trans (IsScalarTower.algebraMap_apply T A L t))
  obtain ⟨w,⟨hw,hy⟩,uniq⟩ := lifts C L κ hunit φ onto ⟨2,nil⟩ U center Y square
  let s := (Spec.preimage w).hom
  have he : π.toRingHom.comp s = algebraMap A L := by
    have h := congrArg Spec.preimage hw
    rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map] at h
    exact congrArg CommRingCat.Hom.hom h
  have ht : s.comp (algebraMap T A) = algebraMap T C := by
    have h := congrArg Spec.preimage hy
    rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map] at h
    exact congrArg CommRingCat.Hom.hom h
  refine ⟨{ s with commutes' := fun t => RingHom.congr_fun ht t },
    fun x => RingHom.congr_fun he x, ?_⟩
  intro g hg
  have eq : Spec.map (CommRingCat.ofHom g.toRingHom) = w := by
    apply uniq
    constructor
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hg))
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext g.comp_algebraMap)
  have h := congrArg Spec.preimage eq
  rw [Spec.preimage_map] at h
  exact AlgHom.ext fun x => RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) x

end Schubert.Witness
