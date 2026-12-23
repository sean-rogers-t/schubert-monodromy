module

public import ThreeBridge.TraitPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Local normality on the special fiber

For a finite affine chart of the whole pullback to the base stalk, its
maximal ideals map into the special fiber. Normality at those points
suffices, and is also necessary when the chart algebra is a domain.
A single lift of the generic point implies surjectivity for a proper map.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Trait

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart

variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)

/-- Every maximal ideal in the finite chart lies above the closed point
of the local base. -/
theorem over_maximal [Module.Finite (Ring b) S] (t : PrimeSpectrum S)
    [t.asIdeal.IsMaximal] : f (C.j t) = b := by
  have he : PrimeSpectrum.comap (algebraMap (Ring b) S) t = closedPoint (Ring b) := by
    apply PrimeSpectrum.ext
    exact eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal
      (R := Ring b) t.asIdeal)
  change (C.j ≫ f) t = b
  rw [C.pb.w]
  change Y.fromSpecStalk b (PrimeSpectrum.comap (algebraMap (Ring b) S) t) = b
  rw [he]
  exact Scheme.fromSpecStalk_closedPoint

include C in
/-- It suffices to know normality of the source at points over b. -/
theorem normal_of_fiber [IsDomain S] [Module.Finite (Ring b) S]
    (h : ∀ x : X, f x = b → IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let t : PrimeSpectrum S := ⟨p, hp.isPrime⟩
  have : t.asIdeal.IsMaximal := hp
  have := C.stalk_iso t
  let e := asIso (C.j.stalkMap t) ≪≫ Spec.stalkIso ↧S t
  have := h (C.j t) (C.over_maximal t)
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv

include C in
/-- Normality of the chart forces normality at every source point
over the special point. This implication does not use finiteness. -/
theorem normal_on_fiber [IsDomain S] [IsIntegrallyClosed S] (x : X) (hx : f x = b) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨t, rfl⟩ := C.onto x (by rw [hx])
  let e := asIso (C.j.stalkMap t) ≪≫ Spec.stalkIso ↧S t
  let t' : PrimeSpectrum S := t
  have hp : t'.asIdeal.IsPrime := t'.isPrime
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime t'.asIdeal)
    t'.asIdeal.primeCompl t'.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv.symm

include C in
theorem normal_iff_fiber [IsDomain S] [Module.Finite (Ring b) S] :
    IsIntegrallyClosed S ↔ ∀ x : X, f x = b → IsIntegrallyClosed (X.presheaf.stalk x) :=
  ⟨fun _ ↦ C.normal_on_fiber, C.normal_of_fiber⟩

end Chart

/-- The finite normal model requires the source stalks only over b. -/
theorem finite_normal_chart_local (f : X ⟶ Y) (b : Y)
    [IsFinite (pullback.snd f (Y.fromSpecStalk b))] [IsIntegral X] [Surjective f]
    [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
    (hn : ∀ x : X, f x = b → IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ FaithfulSMul (Ring b) S ∧
      IsDomain S ∧ IsIntegrallyClosed S ∧ Nonempty (Chart f b S) := by
  obtain ⟨S, _, _, hfin, ⟨C⟩⟩ := affine f b
  have dom := C.domain
  have faith := C.faithful
  have : Module.IsTorsionFree (Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨S, inferInstance, inferInstance, hfin, Module.free_of_finite_type_torsion_free',
    faith, dom, C.normal_of_fiber hn, ⟨C⟩⟩

variable [IsIntegral Y] {E : Type u} [Field E]

/-- One point lying over the generic point suffices for a proper map. -/
theorem surjective_of_generic_mem (f : X ⟶ Y) [IsProper f]
    (h : genericPoint Y ∈ Set.range f) : Surjective f :=
  ⟨fun y ↦ (genericPoint_specializes y).mem_closed f.isClosedMap.isClosed_range h⟩

/-- A single lift over a function-field extension supplies that point. -/
theorem surjective_of_generic_lift (f : X ⟶ Y) [IsProper f]
    [e : Algebra Y.functionField E]
    (h : Nonempty (@FiberLift X Y Y.functionField inferInstance f
      (Y.fromSpecStalk (genericPoint Y)) E inferInstance e)) : Surjective f := by
  obtain ⟨x, hx⟩ := h
  apply surjective_of_generic_mem f
  refine ⟨x (closedPoint E), ?_⟩
  change (x ≫ f) (closedPoint E) = _
  rw [hx]
  change Y.fromSpecStalk (genericPoint Y)
    (PrimeSpectrum.comap (algebraMap Y.functionField E) (closedPoint E)) = _
  have he : PrimeSpectrum.comap (algebraMap Y.functionField E) (closedPoint E) =
      closedPoint Y.functionField :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) _ _
  rw [he]
  exact Scheme.fromSpecStalk_closedPoint

/-- Equivalent input with the generic lift written over the fixed stalk. -/
theorem surjective_of_trait_lift (f : X ⟶ Y) [IsProper f] (b : Y)
    [Algebra Y.functionField E] [Algebra (Ring b) E] [IsScalarTower (Ring b) Y.functionField E]
    (h : Nonempty (Lift f b E)) : Surjective f := by
  obtain ⟨x, hx⟩ := h
  exact surjective_of_generic_lift (E := E) f ⟨x, hx.trans (point_generic_field b E)⟩

end ThreePlane.Trait
