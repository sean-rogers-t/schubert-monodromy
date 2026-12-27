module

public import ThreeGlobal.ExchangeGaugeShort

/-!
# The nearest rule, including every conjugate

The absolute side needs no regularity for the displacement of the
shorter pair. All swaps of the chosen inertia generator have the
displacement defining the single equation in use.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField Block Wreath

theorem Wreath.EqualOnShorter.conjugate
    {G Ω C D : Type} [Group G] [LinearOrder D]
    {π : G →* Equiv.Perm Ω} {d : Ω → Ω → D} {color : Ω → C} {f : G}
    (s : EqualOnShorter (π f) d color) (hd : PreservesDistance π d)
    (stable : ∀ h u v, color u = color v → color (π h u) = color (π h v)) (h : G) :
    EqualOnShorter (π (h*f*h⁻¹)) d color := by
  intro x y
  obtain ⟨x,rfl⟩ := (π h).surjective x
  obtain ⟨y,rfl⟩ := (π h).surjective y
  have eq (w : Ω) : π (h*f*h⁻¹) (π h w) = π h (π f w) := by
    rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Equiv.Perm.mul_apply]
  rw [eq,eq,hd,hd]
  intro mx my ne op lt
  exact stable h x y (s x y (fun e => mx (congrArg _ e)) (fun e => my (congrArg _ e))
    (fun e => ne (congrArg _ e)) (fun e => op (congrArg _ e)) lt)

namespace PacketChart

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}
    {f : fixing K ar} (g : PacketChart K r) {H : Fiber ar r}
    [Fintype ι] [CharZero K] [IsAlgClosed L] (q : Problem K ar r)
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (hf : f ∈ arrowInertia K ar) (mv : action K ar r f H ≠ H)
    (np : p ≠ 0)
    (ideal : incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) =
      Ideal.span {p})

include hf mv np ideal

theorem nearest_inside (abs : AbsoluteAt (Equiv.refl _) p) (h : fixing K ar) :
    EqualOnShorter (action K ar r (h*f*h⁻¹)) dist₀ (g.color q g.inSlot (Equiv.refl _) p) := by
  refine EqualOnShorter.conjugate (π := action K ar r) (f := f) ?_ dist₀_invariant
    (g.color_stable q _ _ _) h
  intro X Y u v _ _ lt
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u v lt
  rw [q.inertia_shift hf H X mv u] at ideal
  exact g.depends_inside_color q np X Y (s.inside ideal (.inl abs))

theorem nearest_outside (abs : AbsoluteAt (Equiv.sumComm _ _) p) (h : fixing K ar) :
    EqualOnShorter (action K ar r (h*f*h⁻¹)) dist₀ (g.color q g.outSlot (Equiv.sumComm _ _) p) := by
  refine EqualOnShorter.conjugate (π := action K ar r) (f := f) ?_ dist₀_invariant
    (g.color_stable q _ _ _) h
  intro X Y u v _ _ lt
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u v lt
  rw [q.inertia_shift hf H X mv u] at ideal
  exact g.depends_outside_color q np X Y (s.outside ideal (.inl abs))

end PacketChart
end ThreePlane.Exchange
