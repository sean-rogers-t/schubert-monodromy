module

public import Schubert.TraitClosed

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)


/- A single simple branch point transfers to the finite algebra. -/
include C in
theorem indices {x : X} (hx : f x = b)
    [IsDomain (Ring x)] [IsDiscreteValuationRing (Ring x)]
    (unique : ∀ y : X, f y = b → y ≠ x → y ∈ ProperOpen.etalePart f)
    (iso : Function.Bijective (f.residueFieldMap x).hom)
    (sq : Double.fiberIdealAt f x = maximalIdeal (Ring x) ^ 2) :
    ∃ p : (maximalIdeal (Ring b)).primesOver S,
      p.val.ramificationIdx (Ring b) = 2 ∧ p.val.inertiaDeg (Ring b) = 1 ∧
      ∀ q : (maximalIdeal (Ring b)).primesOver S, q ≠ p → q.val.ramificationIdx (Ring b) = 1 := by
  obtain ⟨t,rfl⟩ := C.onto x (hx ▸ specializes_refl _)
  let u : PrimeSpectrum S := t
  have hu : u.asIdeal.LiesOver (maximalIdeal (Ring b)) := (C.closed_iff u).mpr hx
  let p : (maximalIdeal (Ring b)).primesOver S := ⟨u.asIdeal,u.isPrime,hu⟩
  obtain ⟨A,B,hl,loc,tow,eq,res⟩ := C.at_closed u hx
  refine ⟨p,ramification_pow (Ring b) u.asIdeal (Ring (C.j u)) 2 (eq.trans sq),
    inertia_one (Ring b) u.asIdeal (Ring (C.j u)) (res iso),?_⟩
  intro q hq
  let v : PrimeSpectrum S := ⟨q.val,q.property.1⟩
  have hv : v.asIdeal.LiesOver (maximalIdeal (Ring b)) := q.property.2
  have hy := (C.closed_iff v).mp hv
  have he := unique (C.j v) hy fun h => hq (Subtype.ext
    (congrArg (fun z : Spec ↧S => (show PrimeSpectrum S from z).asIdeal)
      (C.j.isEmbedding.injective h)))
  obtain ⟨A',B',_,loc',tow',e',_⟩ := C.at_closed v hy
  exact ramification_one (Ring b) v.asIdeal (Ring (C.j v)) (e'.trans (etale_point he))

end Chart

end Schubert.Trait
