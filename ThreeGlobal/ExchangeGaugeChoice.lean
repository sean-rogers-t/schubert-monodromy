module

public import ThreeGlobal.ExchangeGaugePair

/-!
# One orientation over all receiving fields

A single choice at a nearest swap supplies both the absolute equation
for that displacement and the scalar comparison for marks of that size.
The equation need not remain prime at arbitrary nongeneric points.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField Block

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r b t : VectorZ ι n} {d : ArmVertex ι n → ℕ}
    {ar : ι → Arrows n L} {f : fixing K ar}

namespace Block

/-- Absolute primality on substitution of an independent tested block. -/
def AbsoluteAt (e : J ≃ Index d ⊕ T) (p : MvPolynomial J K) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] (N : Family d E),
    AlgebraicIndependent K (values N) → Prime (plug K e (values N) p)

/-- A scalar comparison for a free pointed block, not for arbitrary marks. -/
def RegularAt (K : Type) [Field K] (d : ArmVertex ι n → ℕ) (t : VectorZ ι n) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] (N : Family d E) (B : Subspaces d E),
    keeps N B → ranks B = t → AlgebraicIndependent K (values N) → FreeMark K N B →
    RegularMark K N B

theorem uniform_side [Fintype ι] [CharZero K] [IsAlgClosed L]
    {e : J ≃ Index d ⊕ T} {p : MvPolynomial J K} {M : Family d L} {A : Subspaces d L}
    (a : AlgebraicIndependent K (values M)) (h : keeps M A) (hr : ranks A = t)
    (m : FreeMark K M A) (s : CutRegular K M A) (hp : Prime (plug K e (values M) p)) :
    AbsoluteAt e p ∧ RegularAt K d t := by
  constructor
  · intro E _ _ N hn
    exact transfer_prime e hp ((algebraicIndependent_iff_ker_eq_bot.mp a).trans
      (algebraicIndependent_iff_ker_eq_bot.mp hn).symm)
  intro E _ _ _ N B k rB u v
  exact s.regular_mark h k (hr.trans rB.symm) a u m v

end Block

namespace PacketChart

variable [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (g : PacketChart K r) {π : Fiber ar r → Fiber ar t} {H : Fiber ar r}

theorem uniform_orientation (q : Problem K ar r) (m : Minimum ar r b)
    (c : CliqueMap K ar r b t π) (hf : f ∈ arrowInertia K ar)
    (edge : Edge b H (action K ar r f H)) :
    ∃ p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K, Prime p ∧
    incidenceIdeal K g.inside g.outside b = Ideal.span {p} ∧
    ((AbsoluteAt (Equiv.refl _) p ∧ RegularAt K g.inside (asInt g.inside - b)) ∨
      (AbsoluteAt (Equiv.sumComm _ _) p ∧ RegularAt K g.outside b)) := by
  obtain ⟨R,E,_,_,_,_,_,j,ρ,_,i,x,a,z⟩ := g.motion q hf
  obtain ⟨U,V,hu,hv,red⟩ := z.lifts H (m.ne edge).symm
  let D : Duo f j ρ H := ⟨g,U,V,hu,hv,red⟩
  obtain ⟨p,hp,ideal,h⟩ := D.absolute_side q m c edge z.injective i x z.ordinary z.special z.height
  let X := fun v => (U v).map j
  let Y := fun v => (V v).map j
  let P := action K ar r f H
  have hx : g.packet X = H.val := hu
  have hy : g.packet Y = P.val := hv
  have keep : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have free := g.free_labels q ((rk_nonneg _).trans_eq H.property.2) keep
  have both := free_marked_pair (P := P) q hx
  refine ⟨p,hp,ideal,?_⟩
  rcases h with ⟨_,reg,abs⟩|⟨_,reg,abs⟩
  · left
    exact uniform_side (M := g.restriction X ar) (A := g.insidePart X P.val)
      (e := Equiv.refl _) (p := p) (free.comp Sum.inl Sum.inl_injective) (g.insidePart_keeps keep P.property.1)
      (by rw [← hy,g.inside_slot,hx,hy,show shift H.val P.val = b from edge]) both.1 reg abs
  right
  exact uniform_side (M := g.quotient X ar) (A := g.outsidePart X P.val)
    (e := Equiv.sumComm _ _) (p := p) (free.comp Sum.inr Sum.inr_injective) (g.outsidePart_keeps keep P.property.1)
    (by rw [← hy,g.outside_slot,hx,hy]; exact edge) both.2 reg abs

end PacketChart
end ThreePlane.Exchange
