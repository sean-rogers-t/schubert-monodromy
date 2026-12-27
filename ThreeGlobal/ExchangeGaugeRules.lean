module

public import ThreeGlobal.ExchangeGaugeConsumers

/-!
# Equality and specialization rules for the graph coefficient colors

The ordinary input is equality of defined coefficient lines. At a
critical pair the input is only vanishing of the specialized minors.
Genericity of the partner block permits the same compensated motion
argument. No primality or regularity for the comparison pair is needed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block CutField Wreath

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}
    [Fintype ι] [CharZero K] (g : PacketChart K r) (q : Problem K ar r)
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}

theorem color_inside_depends (H P : Fiber ar r)
    (h : g.color q g.inSlot (Equiv.refl _) p H = g.color q g.inSlot (Equiv.refl _) p P)
    (np : p ≠ 0) : Depends (Equiv.refl _) true p (asInt g.inside - shift H.val P.val) := by
  obtain ⟨X,hx⟩ := g.ordinary_coordinates q H
  obtain ⟨Y,hy⟩ := g.ordinary_coordinates q P
  have m := Minors.of_associated ((g.color_eq q _ _ _ hx hy).mp h)
  rw [← hx,← hy]
  exact (Comparison.ordinary q hx hy).inside np m

theorem color_outside_depends (H P : Fiber ar r)
    (h : g.color q g.outSlot (Equiv.sumComm _ _) p H = g.color q g.outSlot (Equiv.sumComm _ _) p P)
    (np : p ≠ 0) : Depends (Equiv.sumComm _ _) false p (shift H.val P.val) := by
  obtain ⟨X,hx⟩ := g.ordinary_coordinates q H
  obtain ⟨Y,hy⟩ := g.ordinary_coordinates q P
  have m := Minors.of_associated ((g.color_eq q _ _ _ hx hy).mp h)
  rw [← hx,← hy]
  exact (Comparison.ordinary q hx hy).outside np m

variable [IsAlgClosed L] {f : fixing K ar}

theorem specialize_inside (np : p ≠ 0) (hf : f ∈ arrowInertia K ar) :
    ShorterRule (action K ar r f) dist₀ (g.color q g.inSlot (Equiv.refl _) p) := by
  intro H P u v _ _ h lt
  have iv := (q.inertia_signed hf).involutive
  have w : action K ar r f (action K ar r f P) ≠ action K ar r f P := by rw [iv]; exact v.symm
  have t : dist₀ H (action K ar r f P) < dist₀ (action K ar r f H) (action K ar r f P) := by
    rwa [dist₀_invariant]
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u w t
  have z := s.longer g.inSlot (Equiv.refl _) p (by rwa [iv])
  have d := s.comparison.inside np z
  rw [s.same_shift] at d
  exact g.depends_inside_color q np _ _ d

theorem specialize_outside (np : p ≠ 0) (hf : f ∈ arrowInertia K ar) :
    ShorterRule (action K ar r f) dist₀ (g.color q g.outSlot (Equiv.sumComm _ _) p) := by
  intro H P u v _ _ h lt
  have iv := (q.inertia_signed hf).involutive
  have w : action K ar r f (action K ar r f P) ≠ action K ar r f P := by rw [iv]; exact v.symm
  have t : dist₀ H (action K ar r f P) < dist₀ (action K ar r f H) (action K ar r f P) := by
    rwa [dist₀_invariant]
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u w t
  have z := s.longer g.outSlot (Equiv.sumComm _ _) p (by rwa [iv])
  have d := s.comparison.outside np z
  rw [s.same_shift] at d
  exact g.depends_outside_color q np _ _ d

end ThreePlane.Exchange.PacketChart
