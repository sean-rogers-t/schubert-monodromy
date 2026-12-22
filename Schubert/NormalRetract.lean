module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public section

/-! # Integral closedness by an algebra retract

The retraction need not extend to fraction fields. Instead, clear the
denominator in the larger normal domain and apply the retraction only
to the resulting equality in that ring.
-/

namespace Schubert.Smoothing
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

theorem normal_retract {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] (i : R →+* S) (p : S →+* R) (h : Function.LeftInverse p i) :
    IsIntegrallyClosed R := by
  have : IsDomain R := h.injective.isDomain i
  let j := (algebraMap S (FractionRing S)).comp i
  have inj : Function.Injective j := (IsFractionRing.injective _ _).comp h.injective
  let f : FractionRing R →+* FractionRing S := IsFractionRing.lift inj
  have lift (r : R) : f (algebraMap R (FractionRing R) r) = j r :=
    IsFractionRing.lift_algebraMap inj r
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x hx
  have integral : _root_.IsIntegral S (f x) :=
    _root_.IsIntegral.map_of_comp_eq i f (RingHom.ext fun r => (lift r).symm) hx
  obtain ⟨s,hs⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance integral
  obtain ⟨a,b,hb,frac⟩ := IsFractionRing.div_surjective R x
  have nz : algebraMap R (FractionRing R) b ≠ 0 := by
    rw [Ne,IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.ne_zero hb
  have num : algebraMap R (FractionRing R) a = x * algebraMap R (FractionRing R) b :=
    (div_eq_iff nz).mp frac
  have clear : i a = s * i b := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul,hs]
    exact (lift a).symm.trans ((congrArg f num).trans
      ((map_mul f _ _).trans (congrArg (f x * ·) (lift b))))
  have eq : a = p s * b := by
    simpa only [h _,map_mul] using congrArg p clear
  exact ⟨p s,mul_right_cancel₀ nz (by rw [← map_mul,← eq,num])⟩

end Schubert.Smoothing
