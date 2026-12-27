module

public import ThreeGlobal.BranchArrowPlace
import all ThreeGlobal.BranchArrowValuation
public import Mathlib.RingTheory.Localization.Integral

/-!
# The valuation ring attached to a divisorial inertia element

Retain the integral numerator and denominator in the localization
underlying the local model. This also gives a valuation ring in the
relative algebraic closure when the ambient field is larger.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open ThreePlane.Pair ThreePlane.Place

variable {R A F L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [CharZero F] [Field L] [Field Ω]
    [Algebra R F] [IsFractionRing R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [Algebra R Ω] [CommRing A] [IsDomain A]

omit [CharZero F] in
theorem valuation_of_compares (j : A →+* L) (hj : Function.Injective j)
    (hc : Compares F j) (integral : ∀ x, IsIntegral F (j x)) : ValuationRing A := by
  have : PreValuationRing A := by
    constructor
    intro a b
    by_cases ha : j a = 0
    · exact ⟨0,.inr (hj (by rw [map_mul,map_zero,mul_zero,ha]))⟩
    by_cases hb : j b = 0
    · exact ⟨0,.inl (hj (by rw [map_mul,map_zero,mul_zero,hb]))⟩
    rcases hc (j b / j a) ((integral b).div (integral a)).isAlgebraic with ⟨c,h⟩|⟨c,h⟩
    · exact ⟨c,.inl (hj (by rw [map_mul,h,mul_div_cancel₀ _ ha]))⟩
    exact ⟨c,.inr (hj (by rw [map_mul,h,inv_div,mul_div_cancel₀ _ hb]))⟩
  exact .mk

variable [IsLocalHom (algebraMap R Ω)]

theorem local_integral_model (ψ : integralClosure R L →ₐ[R] Ω) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : ValuationRing T)
      (_ : Algebra R T) (f : T →ₐ[R] L) (ρ : T →ₐ[R] Ω),
      Function.Injective f ∧ IsLocalHom ρ ∧ Compares F f.toRingHom ∧
      (∀ z : T, ∃ a b : T, IsIntegral R (f a) ∧ IsIntegral R (f b) ∧
        ρ b ≠ 0 ∧ z * b = a) ∧
      ∀ σ : L ≃ₐ[F] L, Inertial ψ σ → ∀ z : T, ∃ y : T, f y = σ (f z) ∧ ρ y = ρ z := by
  let D := integralClosure R L
  let P : Ideal D := ψ.ker
  have : P.IsPrime := RingHom.ker_isPrime _
  let T := AtValue ψ.toRingHom
  have hu (z : P.primeCompl) : IsUnit (D.val z.val) :=
    isUnit_iff_ne_zero.mpr (fun h => z.property (show ψ z.val = 0 from by
      rw [show z.val = 0 from Subtype.ext h, map_zero]))
  let f : T →ₐ[R] L := IsLocalization.liftAlgHom hu
  let w : T →ₐ[R] Ω := {
    toRingHom := localValue ψ.toRingHom
    commutes' := fun c => by
      rw [IsScalarTower.algebraMap_apply R D T]
      exact (DFunLike.congr_fun (localValue_comp ψ.toRingHom) _).trans (ψ.commutes c) }
  have : IsLocalHom w := ⟨fun a => (isUnit_map_iff (localValue ψ.toRingHom) a).mp⟩
  let v := IsScalarTower.toAlgHom R D T
  have hf (z) : f (v z) = z.val := IsLocalization.lift_eq hu z
  have hw (z) : w (v z) = ψ z := DFunLike.congr_fun (localValue_comp ψ.toRingHom) z
  have inj : Function.Injective f := by
    apply (IsLocalization.lift_injective_iff (g := D.val.toRingHom) hu).mpr
    intro a b
    exact (IsLocalization.injective T P.primeCompl_le_nonZeroDivisors).eq_iff.trans
      Subtype.val_injective.eq_iff.symm
  have comp := compares (F := F) f w v hf
  have frac (z : T) : ∃ a b : T, IsIntegral R (f a) ∧ IsIntegral R (f b) ∧
      w b ≠ 0 ∧ z * b = a := by
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl z
    exact ⟨v a,v b.val,by rw [hf]; exact a.property,by rw [hf]; exact b.val.property,
      (hw b.val).trans_ne b.property,he⟩
  have integral (z : T) : IsIntegral F (f z) := by
    obtain ⟨a,b,ha,hb,nz,eq⟩ := frac z
    have ne : f b ≠ 0 := by
      intro zero
      exact nz (by rw [show b = 0 from inj (zero.trans (map_zero f).symm),map_zero])
    have e : f z = f a / f b := (eq_div_iff ne).mpr (by rw [← map_mul,eq])
    rw [e]
    exact ha.tower_top.div hb.tower_top
  have : ValuationRing T := valuation_of_compares f.toRingHom inj comp integral
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,f,w,inj,
    inferInstance,comp,frac,fun σ hσ z => ?_⟩
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl z
  exact carry_fraction ψ f w v hf hw σ hσ z a b.val b.property he

end ThreePlane.Exchange.Branch
