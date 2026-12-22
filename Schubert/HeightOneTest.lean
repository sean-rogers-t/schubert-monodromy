module

public import Schubert.HeightOneChains
public import Schubert.HeightOneScalar

@[expose] public section

/-! # A codimension test at field-valued points

To bound codimension by one, it suffices to factor local tests whose
residue field is the prescribed field. The original field may be a
proper extension of the scheme point's residue field.
-/

namespace Schubert.ThreePoints
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

theorem coheight_test {X : Scheme.{u}} {K : Type u} [Field K] (f : Spec ↧K ⟶ X)
    (fac : ∀ (S : Type u) [CommRing S] [IsLocalRing S] (g : Spec ↧S ⟶ X) (σ : S →+* K),
      Function.Surjective σ → (∀ r, σ r ≠ 0 → IsUnit r) →
      Spec.map (CommRingCat.ofHom σ) ≫ g = f →
      ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (j : Spec ↧S ⟶ Spec ↧A)
        (h : Spec ↧A ⟶ X), j ≫ h = g ∧ j (closedPoint S) = closedPoint A ∧
          (maximalIdeal A).height ≤ 1) :
    Order.coheight (f (closedPoint K)) ≤ 1 := by
  let x := f (closedPoint K)
  let R := X.presheaf.stalk x
  let ρ : R ⟶ ↧K := Scheme.stalkClosedPointTo f
  let : IsLocalHom ρ.hom := Scheme.isLocalHom_stalkClosedPointTo f
  obtain ⟨S,_,_,i,σ,flat,loc,e,sur,unit⟩ := Elimination.surjective_extension ρ.hom
  let j : R ⟶ ↧S := CommRingCat.ofHom i
  have eq : Spec.map (CommRingCat.ofHom σ) ≫ Spec.map j ≫ X.fromSpecStalk x = f := by
    have hj : j ≫ CommRingCat.ofHom σ = ρ := CommRingCat.hom_ext e
    rw [← Spec.map_comp_assoc,hj]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
  obtain ⟨A,_,_,t,h,he,hc,dim⟩ := fac S _ σ sur unit eq
  exact coheight_le_of_flat_factor x j flat t h he hc dim

end Schubert.ThreePoints
