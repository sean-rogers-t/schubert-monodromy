module

public import ThreeGlobal.BranchLabelPlaceClear
import all ThreeGlobal.BranchArrowPlace

/-!
# An affine valuation model with integral denominators

The place above a height-one divisor is represented by a valuation
domain in the ambient field. Each element is a fraction of elements
integral over the original coordinate algebra. Its denominator is
nonzero in the residue field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open ThreePlane.Pair ThreePlane.Place ThreePlane.Trait ThreePlane.Cover
open AlgebraicGeometry CategoryTheory MvPolynomial

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_model [CharZero K] [Fintype I] {x : I → L} {σ : L ≃ₐ[coordField K x] L}
    (h : σ ∈ inertia K x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A) (_ : Algebra K A)
      (E : Type) (_ : Field E) (_ : Algebra K E)
      (j : A →ₐ[K] L) (ρ : A →ₐ[K] E) (u : I → A),
      Function.Injective j ∧ IsLocalHom ρ ∧ Compares (coordField K x) j.toRingHom ∧
      j ∘ u = x ∧ (entryIdeal K (ρ ∘ u)).height = 1 ∧
      (∀ z : A, ∃ a b : A, _root_.IsIntegral (Algebra.adjoin K (Set.range x)) (j a) ∧
        _root_.IsIntegral (Algebra.adjoin K (Set.range x)) (j b) ∧ ρ b ≠ 0 ∧ z * b = a) ∧
      ∀ n : ℕ, ∀ z : A, ∃ y : A, j y = (σ^n) (j z) ∧ ρ y = ρ z := by
  classical
  obtain ⟨b,ht,_,_,_,_,he,E,_,_,_,_,_,ψ,hψ⟩ := h
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have : CharZero (coordField K x) :=
    charZero_of_injective_algebraMap (algebraMap K (coordField K x)).injective
  obtain ⟨_,_,_,_,v,hv,hv'⟩ := stalk_coordinates (x := x) b ht he E
  obtain ⟨A,_,_,_,_,f,w,hf,hw,hc,frac,hs⟩ := local_integral_model (F := coordField K x) ψ
  let : Algebra K A := Algebra.compHom A (algebraMap K (Ring b))
  have : IsScalarTower K (Ring b) A := IsScalarTower.of_algebraMap_eq' rfl
  let j := f.restrictScalars K
  let ρ := w.restrictScalars K
  let u := algebraMap (Ring b) A ∘ v
  have eu : ρ ∘ u = algebraMap (Ring b) E ∘ v := funext fun i => w.commutes _
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,E,inferInstance,
    inferInstance,j,ρ,u,hf,⟨fun a => (isUnit_map_iff w a).mp⟩,hc,
    (funext fun i => f.commutes (v i)).trans hv,eu.symm ▸ hv',?_,?_⟩
  · let R := MvPolynomial I K
    let p : PrimeSpectrum R := b
    let : Algebra R (Ring b) := StructureSheaf.stalkAlgebra R p
    have : IsLocalization.AtPrime (Ring b) p.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R p
    let : Algebra R L := (aeval (R := K) x).toRingHom.toAlgebra
    have : IsScalarTower R (Ring b) L := by
      apply IsScalarTower.of_algebraMap_eq'
      unfold point at he
      rw [Spec.fromSpecStalk_eq'] at he
      suffices eq : CommRingCat.ofHom (algebraMap R L) =
          CommRingCat.ofHom ((algebraMap (Ring b) L).comp (algebraMap R (Ring b))) from
        congrArg CommRingCat.Hom.hom eq
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact he.symm
    have promote (z : L) (hz : _root_.IsIntegral R z) :
        _root_.IsIntegral (Algebra.adjoin K (Set.range x)) z := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact _root_.IsIntegral.map_of_comp_eq (aeval (R := K) x).rangeRestrict.toRingHom
        (RingHom.id L) rfl hz
    intro z
    obtain ⟨a,c,ha,hc,nz,eq⟩ := clear_integral_fractions p.asIdeal.primeCompl f w frac z
    exact ⟨a,c,promote _ ha,promote _ hc,nz,eq⟩
  intro n z
  induction n with
  | zero => exact ⟨z,by rw [pow_zero]; rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,e,e'⟩ := ih
    obtain ⟨t,ht,ht'⟩ := hs σ hψ y
    exact ⟨t,ht.trans ((congrArg σ e).trans (by rw [pow_succ']; rfl)),ht'.trans e'⟩

end ThreePlane.Exchange.Branch
