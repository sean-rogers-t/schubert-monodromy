module

public import Schubert.HeightOneDisplay
public import Schubert.HeightOneFrames
public import Schubert.CriticalLocus

@[expose] public section

/-! # A principal graph frame maps to codimension at most one

Apply the local factorization test on the entire marked source, lifting
the prescribed graph frame and retaining each chosen line. Neither
the number of solutions nor dominance of the projection is used.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Global FrameMap FrameInputs Intrinsic
open Elimination Relative IsLocalRing

universe u
variable (k : Type u) [Field k] {K S α β ι : Type u} [Field K] [Algebra k K] [CommRing S]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem principal_display_factor [Algebra k S] (ρ : S →ₐ[k] K)
    (sur : Function.Surjective ρ) (unit : ∀ r, ρ r ≠ 0 → IsUnit r)
    (D : Data S α β a) (z : SFrame K α β a)
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (e : Displays (mapTotal ρ.toRingHom D) z) (hz : Principal k (entries z)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra k A)
      (φ : A →ₐ[k] S) (C : Data A α β a), mapTotal φ.toRingHom C = D ∧
        (∀ r, ρ (φ r) ≠ 0 → IsUnit r) ∧ (maximalIdeal A).height ≤ 1 := by
  obtain ⟨w,hw,sp⟩ := lift_display ρ.toRingHom sur unit D z e inj
  have eq : ρ ∘ sEquiv (a := a) w = entries z := by
    rw [← hw]
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  obtain ⟨A,_,_,_,φ,x,hx,hu,dim⟩ :=
    principal_factor ρ unit (sEquiv (a := a) w) (eq.symm ▸ hz)
  let v := (sEquiv (a := a) (α := α) (β := β)).symm x
  have hv : sourceMap φ.toRingHom v = w := by
    apply (sEquiv (a := a)).injective
    rw [← hx]
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  have red : sourceMap (ρ.comp φ).toRingHom v = z := by
    change sourceMap ρ.toRingHom (sourceMap φ.toRingHom v) = z
    rw [hv,hw]
  obtain ⟨C,hC⟩ := displays_of_special (ρ.comp φ).toRingHom hu v (red.symm ▸ inj)
  refine ⟨A,inferInstance,inferInstance,inferInstance,φ,C,?_,hu,dim⟩
  exact (hC.map φ.toRingHom).unique (hv.symm ▸ sp)

/-- The upper bound needs only principal relations and actual marked
coordinates. It applies even to a choice of mark in an excess intersection. -/
theorem displayed_coheight {T : Data K α β a} {z : SFrame K α β a}
    (h : Displays T z) (inj : ∀ i, Function.Injective (frame (forget z) i))
    (hz : Principal k (entries z)) : Order.coheight (point k T) ≤ 1 := by
  unfold point
  apply ThreePoints.coheight_test
  intro S _ _ g σ sur unit e
  obtain ⟨_,D,rfl⟩ := marked_test k g
  have he := congrArg (fun u : Spec ↧K ⟶ Relative.Marked k α β a => u ≫ toField k α β a) e
  rw [Category.assoc,marked_field,marked_field,← Spec.map_comp,Spec.map_inj] at he
  let ρ : S →ₐ[k] K := { σ with
    commutes' := fun r => congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of K => u.hom r) he }
  have eq : mapTotal ρ.toRingHom D = T := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ _ = _ at e
    rw [marked_natural] at e
    have he' := congrArg (fun u : Spec ↧K ⟶ Relative.Marked k α β a => u ≫ toAbsolute k α β a) e
    rw [marked_absolute,marked_absolute] at he'
    exact ((problem α β a).source _).symm.injective he'
  obtain ⟨A,_,_,_,φ,C,hC,hu,dim⟩ := principal_display_factor k ρ sur unit D z inj (eq.symm ▸ h) hz
  refine ⟨A,inferInstance,inferInstance,Spec.map (CommRingCat.ofHom φ.toRingHom),
    marked k (a := a) C,?_,?_,dim⟩
  · rw [marked_natural,hC]
  · have hloc : IsLocalHom (CommRingCat.ofHom φ.toRingHom).hom :=
      ⟨fun r hr => hu r ((show IsUnit (φ r) from hr).map ρ).ne_zero⟩
    exact Spec_closedPoint

/-- Over the line-intersection locus the markings are already determined. -/
theorem AtFrame.coheight_le_one {T : Data K α β a} {z : SFrame K α β a}
    (h : AtFrame T z) (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : Model.LinePoint z) (hz : Derivative.GenericDivisor k (entries z)) :
    Order.coheight (point k T) ≤ 1 :=
  displayed_coheight k (h.displays dim lines) h.full (principal_divisor hz)

end Schubert.Divisorial
