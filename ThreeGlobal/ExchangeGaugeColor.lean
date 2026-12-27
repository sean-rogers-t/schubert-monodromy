module

public import ThreeGlobal.ExchangeGaugeReframe

/-!
# Coefficient lines and specialization in one ambient chart

Associate classes distinguish the nonzero lines over a field.
Specialization transports minors, without trying to specialize a
scalar of proportionality. All ordinary sheets admit coordinates in
the same prescribed chart, as do the two lifts of any moving pair.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Frame
open Branch CutField Block MvPolynomial

variable {K L E R ι I J T : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}

namespace CutField

private def integralPlug (K : Type) [Field K] [Algebra K R] (e : J ≃ I ⊕ T) (x : I → R) :
    MvPolynomial J K →+* MvPolynomial T R :=
  eval₂Hom (C.comp (algebraMap K R)) ((Sum.elim (C ∘ x) X) ∘ e)

private theorem integralPlug_map (e : J ≃ I ⊕ T) (x : I → R) (f : R →ₐ[K] L)
    (p : MvPolynomial J K) :
    MvPolynomial.map f.toRingHom (integralPlug K e x p) = plug K e (f ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [integralPlug,eval₂Hom_C,RingHom.comp_apply,map_C,plug_C]
    exact congrArg C (f.commutes c)
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,plug_X,integralPlug,eval₂Hom_X']
    rw [Function.comp_apply]
    cases e j with
    | inl k => rw [Sum.elim_inl,Function.comp_apply,map_C]; rfl
    | inr k => rw [Sum.elim_inr,map_X,Sum.elim_inr]

theorem specialize_minors (e : J ≃ I ⊕ T) (p : MvPolynomial J K) (x y : I → R)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E)
    (h : Minors (plug K e (j ∘ x) p) (plug K e (j ∘ y) p)) :
    Minors (plug K e (ρ ∘ x) p) (plug K e (ρ ∘ y) p) := by
  rw [← integralPlug_map,← integralPlug_map] at h ⊢
  exact (Minors.reflect j.toRingHom hj h).map ρ.toRingHom

end CutField

namespace PacketChart

variable (g : PacketChart K r) [Fintype ι] [Infinite K]
    (q : Problem K ar r) (i : I → g.Slot) (e : J ≃ I ⊕ T) (p : MvPolynomial J K)

/-- Coordinates of a sheet on the fixed chart. -/
def mark (H : Fiber ar r) : g.Graphs L := (g.ordinary_coordinates q H).choose

theorem packet_mark (H : Fiber ar r) : g.packet (g.mark q H) = H.val :=
  (g.ordinary_coordinates q H).choose_spec

theorem mark_unique {X : g.Graphs L} {H : Fiber ar r} (hx : g.packet X = H.val) :
    g.mark q H = X :=
  g.packet_injective L ((g.packet_mark q H).trans hx.symm)

def color (H : Fiber ar r) : Associates (MvPolynomial T L) :=
  Associates.mk (plug K e (g.parameters (g.mark q H) ar ∘ i) p)

theorem color_eq {H P : Fiber ar r} {X Y : g.Graphs L}
    (hx : g.packet X = H.val) (hy : g.packet Y = P.val) :
    g.color q i e p H = g.color q i e p P ↔
      Associated (plug K e (g.parameters X ar ∘ i) p) (plug K e (g.parameters Y ar ∘ i) p) := by
  rw [color,color,g.mark_unique q hx,g.mark_unique q hy,Associates.mk_eq_mk_iff_associated]

theorem mark_action (f : fixing K ar) (H : Fiber ar r) :
    g.mark q (action K ar r f H) = fun v => (g.mark q H v).map f.val.toAlgHom := by
  apply g.mark_unique q
  rw [action_val,← g.packet_mark q H]
  funext v
  change (g.gauge v).plane _ = conjugatePlane f.val ((g.gauge v).plane _)
  rw [Gauge.plane_map,conjugatePlane_eq_fieldImage]
  rfl

theorem values_action (f : fixing K ar) (H : Fiber ar r) :
    f.val.toAlgHom ∘ (g.parameters (g.mark q H) ar ∘ i) =
      g.parameters (g.mark q (action K ar r f H)) ar ∘ i := by
  rw [g.mark_action q]
  have hv : f.val.toAlgHom ∘ g.parameters (g.mark q H) ar =
      g.parameters (fun v => (g.mark q H v).map f.val.toAlgHom) ar :=
    g.ringParameters_map _ (entries ar) f.val.toAlgHom (funext f.property)
  exact congrArg (· ∘ i) hv

theorem color_stable (f : fixing K ar) (H P : Fiber ar r)
    (h : g.color q i e p H = g.color q i e p P) :
    g.color q i e p (action K ar r f H) = g.color q i e p (action K ar r f P) := by
  unfold color at h ⊢
  rw [Associates.mk_eq_mk_iff_associated] at h ⊢
  have hh := h.map (MvPolynomial.map f.val.toAlgHom.toRingHom)
  rwa [plug_map,plug_map,g.values_action q i,g.values_action q i] at hh

theorem color_specialize {H P : Fiber ar r} {U V : g.Graphs R}
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (hu : g.evalAt U j = H.val) (hv : g.evalAt V j = P.val)
    (h : g.color q i e p H = g.color q i e p P) :
    Minors (plug K e (g.parameters (fun v => (U v).map ρ) a ∘ i) p)
      (plug K e (g.parameters (fun v => (V v).map ρ) a ∘ i) p) := by
  have hd := Minors.of_associated ((g.color_eq q i e p hu hv).mp h)
  rw [← g.ringParameters_map U x j ex,← g.ringParameters_map V x j ex] at hd
  rw [← g.ringParameters_map U x ρ ey,← g.ringParameters_map V x ρ ey]
  exact specialize_minors e p (g.ringParameters U x ∘ i) (g.ringParameters V x ∘ i) j hj ρ hd

end PacketChart
end ThreePlane.Exchange
