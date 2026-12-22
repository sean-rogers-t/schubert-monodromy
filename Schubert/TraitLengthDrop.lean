module

public import Schubert.TraitFiberLength

@[expose] public section

/-!
# The count at a simple rational branch point in any codimension

Read the exceptional index on the scheme-theoretic fiber stalk. No
assumption that either ambient stalk is a DVR is necessary. The finite
algebra at the target is required to be flat for the total rank formula.
-/

noncomputable section
namespace Schubert.Trait
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K] {b : Y} {f : X ⟶ Y}
    {S : Type u} [CommRing S] [Algebra (Ring b) S]

namespace Chart
variable (C : Chart f b S)

include C

theorem length_indices {x : X} (hx : f x = b)
    (unique : ∀ y : X, f y = b → y ≠ x → y ∈ ProperOpen.etalePart f)
    (iso : Function.Bijective (f.residueFieldMap x).hom)
    (len : Module.length (Ring x) (Double.fiberRingAt f x) = 2) :
    ∃ p : (maximalIdeal (Ring b)).primesOver S,
      p.val.ramificationIdx (Ring b) = 2 ∧ p.val.inertiaDeg (Ring b) = 1 ∧
      ∀ q : (maximalIdeal (Ring b)).primesOver S, q ≠ p → q.val.ramificationIdx (Ring b) = 1 := by
  obtain ⟨t,rfl⟩ := C.onto x (hx ▸ specializes_refl _)
  let u : PrimeSpectrum S := t
  have hu : u.asIdeal.LiesOver (maximalIdeal (Ring b)) := (C.closed_iff u).mpr hx
  let p : (maximalIdeal (Ring b)).primesOver S := ⟨u.asIdeal,u.isPrime,hu⟩
  obtain ⟨A,B,_,loc,tow,eq,res⟩ := C.at_closed u hx
  refine ⟨p,?_,inertia_one (Ring b) u.asIdeal (Ring (C.j u)) (res iso),?_⟩
  · change u.asIdeal.ramificationIdx (Ring b) = 2
    rw [ramification_length (Ring b) u.asIdeal (Ring (C.j u)),eq]
    exact (congrArg ENat.toNat len).trans rfl
  intro q hq
  let v : PrimeSpectrum S := ⟨q.val,q.property.1⟩
  have hv : v.asIdeal.LiesOver (maximalIdeal (Ring b)) := q.property.2
  have hy := (C.closed_iff v).mp hv
  have he := unique (C.j v) hy fun h => hq (Subtype.ext
    (congrArg (fun z : Spec ↧S => (show PrimeSpectrum S from z).asIdeal)
      (C.j.isEmbedding.injective h)))
  obtain ⟨A',B',_,loc',tow',e',_⟩ := C.at_closed v hy
  exact ramification_one (Ring b) v.asIdeal (Ring (C.j v)) (e'.trans (etale_point he))

theorem rational_drop [IsDomain (Ring b)] [Module.Finite (Ring b) S] [Module.Flat (Ring b) S]
    [CharZero (maximalIdeal (Ring b)).ResidueField]
    (x : Spec ↧K ⟶ X) (base : Y ⟶ Spec ↧K) (hx : (x ≫ f) ≫ base = 𝟙 _)
    (hb : f (atPoint x) = b)
    (unique : ∀ y : X, f y = b → y ≠ atPoint x → y ∈ ProperOpen.etalePart f)
    (len : Module.length (ring (liftPoint f x)) (ring (liftPoint f x)) = 2) :
    Nat.card (S →ₐ[Ring b] AlgebraicClosure (maximalIdeal (Ring b)).ResidueField) + 1 =
      Module.finrank (Ring b) S :=
  card_drop _ _ (C.length_indices hb unique (rational_residue f x base hx)
    ((fiber_length f x base hx).trans len))

end Chart

end Schubert.Trait
