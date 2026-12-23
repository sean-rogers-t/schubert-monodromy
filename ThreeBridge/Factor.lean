module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# A normal domain detected by simultaneous factorizations

Every localization of S at a maximal ideal factors through the same map
i : S →+* D to a normal domain. The argument adapts the denominator
clearing in Schubert.NormalRetract. There is no global retraction, and
the local maps out of D need not be injective or local.
-/

@[expose] public section

namespace ThreePlane.Factor

variable {S D : Type*} [CommRing S] [CommRing D] (i : S →+* D)

/-- The same first map works for all maximal ideals. -/
def LocalFactors : Prop :=
  ∀ (p : Ideal S) (_ : p.IsMaximal),
    ∃ g : D →+* Localization.AtPrime p, g.comp i = algebraMap S (Localization.AtPrime p)

variable (fac : LocalFactors i)

include fac in
theorem injective : Function.Injective i := by
  intro x y he
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro p hp
  obtain ⟨g,hg⟩ := fac p hp
  rw [← hg, RingHom.comp_apply, map_sub, he, sub_self, map_zero]

include fac in
theorem reflects_dvd {a b : S} (hd : i b ∣ i a) : b ∣ a := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro p hp
  obtain ⟨g,hg⟩ := fac p hp
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hg]
  exact map_dvd g hd

include fac in
theorem normal [IsDomain D] [IsIntegrallyClosed D] :
    IsDomain S ∧ IsIntegrallyClosed S := by
  have hi := injective i fac
  have dom := hi.isDomain i
  refine ⟨dom, (isIntegrallyClosed_iff (FractionRing S)).mpr ?_⟩
  let j := (algebraMap D (FractionRing D)).comp i
  have inj : Function.Injective j := (IsFractionRing.injective _ _).comp hi
  let f : FractionRing S →+* FractionRing D := IsFractionRing.lift inj
  have lift (s : S) : f (algebraMap S (FractionRing S) s) = j s :=
    IsFractionRing.lift_algebraMap inj s
  intro x hx
  have integral : IsIntegral D (f x) :=
    IsIntegral.map_of_comp_eq i f (RingHom.ext fun s => (lift s).symm) hx
  obtain ⟨d,hd⟩ := (isIntegrallyClosed_iff (FractionRing D)).mp inferInstance integral
  obtain ⟨a,b,hb,frac⟩ := IsFractionRing.div_surjective S x
  have nz : algebraMap S (FractionRing S) b ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.ne_zero hb
  have num : algebraMap S (FractionRing S) a = x * algebraMap S (FractionRing S) b :=
    (div_eq_iff nz).mp frac
  have clear : i a = d * i b := by
    apply IsFractionRing.injective D (FractionRing D)
    rw [map_mul, hd]
    exact (lift a).symm.trans ((congrArg f num).trans
      ((map_mul f _ _).trans (congrArg (f x * ·) (lift b))))
  obtain ⟨s,hs⟩ := reflects_dvd i fac (show i b ∣ i a from ⟨d, clear.trans (mul_comm _ _)⟩)
  exact ⟨s, mul_right_cancel₀ nz (by rw [← map_mul, mul_comm s, ← hs, num])⟩

end ThreePlane.Factor
