module

public import ThreeGlobal.ExchangeGaugeMotion
public import Mathlib.Algebra.CharZero.Infinite

/-!
# The critical pair of a shorter comparison in the chosen chart

One common residue field, arrow tuple and pair of graphs give the
two rank divisors, the flatness statement and the specialization of
minor identities from the longer comparison.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {f : fixing K ar} {g : PacketChart K r}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {i : L →ₐ[K] E} {x : Entry ι n → R}
    {H P : Fiber ar r} [Fintype ι]

structure Collision (g : PacketChart K r) (a : ι → Arrows n E) (U : g.Graphs E)
    (b : VectorZ ι n) : Prop where
  height : (entryIdeal K (entries a)).height = 1
  divisor : g.DivisorAt U a b
  ideal : entryIdeal K (g.labels U a) = incidenceIdeal K g.inside g.outside b
  balanced : Balanced a (g.packet U)
  fold : Fold a (g.packet U)
  critical : attained a (g.packet U) ≠ ⊤
  rank : rk (g.packet U) = r

variable [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

theorem Motion.collision (m : g.Motion f j ρ i x a)
    (q : Problem K ar r) (mv : action K ar r f H ≠ H) {U V : g.Graphs R}
    (u : g.evalAt U j = H.val) (v : g.evalAt V j = (action K ar r f H).val)
    (red : ∀ w, (V w).map ρ = (U w).map ρ) :
    g.Collision a (fun w => (U w).map ρ) (shift H.val (action K ar r f H).val) := by
  have : IsDomain R := Function.Injective.isDomain j m.injective
  let d : Duo f j ρ H := ⟨g,U,V,u,v,red⟩
  obtain ⟨D,ideal⟩ := d.rank_incidence q mv m.injective i x m.ordinary m.special m.height
  obtain ⟨bal,crit,fold⟩ := d.fold q mv m.injective i x m.ordinary m.special m.height
  exact ⟨m.height,D,ideal,bal,fold,crit,d.rank⟩

structure ShortPair (g : PacketChart K r) (q : Problem K ar r)
    (f : fixing K ar) (H P : Fiber ar r) (a : ι → Arrows n E) (U V : g.Graphs E) : Prop where
  left : g.Collision a U (shift H.val (action K ar r f H).val)
  right : g.Collision a V (shift P.val (action K ar r f P).val)
  flat : rk (H.val ⊔ P.val) = rk (g.packet U ⊔ g.packet V)
  longer : ∀ {I J T : Type} (l : I → g.Slot) (e : J ≃ I ⊕ T) (p : MvPolynomial J K),
    g.color q l e p H = g.color q l e p (action K ar r f P) →
      Minors (plug K e (g.parameters U a ∘ l) p) (plug K e (g.parameters V a ∘ l) p)

theorem short_pair (g : PacketChart K r) (q : Problem K ar r) (hf : f ∈ arrowInertia K ar)
    (u : action K ar r f H ≠ H) (v : action K ar r f P ≠ P)
    (lt : dist₀ H P < dist₀ (action K ar r f H) P) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsAlgClosed E)
      (a : ι → Arrows n E) (U V : g.Graphs E), g.ShortPair q f H P a U V := by
  obtain ⟨R,E,_,_,_,_,_,j,ρ,_,i,x,a,m⟩ := g.motion q hf
  obtain ⟨U,U',hu,hu',ru⟩ := m.lifts H u
  obtain ⟨V,V',hv,hv',rv⟩ := m.lifts P v
  let d : Duo f j ρ H := ⟨g,U,U',hu,hu',ru⟩
  let e : Duo f j ρ P := ⟨g,V,V',hv,hv',rv⟩
  refine ⟨E,_,_,inferInstance,a,_,_,m.collision q u hu hu' ru,m.collision q v hv hv' rv,
    d.flat_shorter e q hf m u v lt,?_⟩
  intro I J T l eq p h
  have relation := g.color_specialize q l eq p j m.injective ρ x m.ordinary m.special hu hv' h
  rwa [funext rv] at relation

theorem opposite_distance (q : Problem K ar r) (hf : f ∈ arrowInertia K ar)
    (H P : Fiber ar r) : dist₀ (action K ar r f H) P = dist₀ H (action K ar r f P) := by
  have h := dist₀_invariant f H (action K ar r f P)
  rwa [(q.inertia_signed hf).involutive] at h

end ThreePlane.Exchange.PacketChart
