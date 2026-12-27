module

public import ThreeGlobal.ExchangeGaugeDepend
import Mathlib.Algebra.CharZero.Infinite

/-!
# The regularity condition for a mark in arbitrary charts

Only one ordinary point of the chosen rank is used to transfer
regularity. The receiving field and the field of a later test are
allowed to be unrelated to the original field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Block CutField Branch

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}

namespace Block

variable {A : Subspaces d L} {M : Family d L}

theorem keeps.pointed (K : Type) [Field K] [Infinite K] [Algebra K L]
    (h : keeps M A) :
    ∃ (a : Chart K d (ranks A)) (x : a.Slot → L), a.outer x = M ∧
      ∀ v, (a.gauge v).plane (a.gr x v) = A v := by
  obtain ⟨a,X,_,hx,_⟩ := Chart.common K (A := A) (B := A) rfl rfl
  exact ⟨a,a.fill X M,a.outer_fill h hx,hx⟩

def FreeMark (K : Type) [Field K] [Algebra K L] (M : Family d L) (A : Subspaces d L) : Prop :=
  ∀ (a : Chart K d (ranks A)) (x : a.Slot → L), a.outer x = M →
    (∀ v, (a.gauge v).plane (a.gr x v) = A v) → AlgebraicIndependent K x

def RegularMark (K : Type) [Field K] [Algebra K L] (M : Family d L) (A : Subspaces d L) : Prop :=
  ∀ (a : Chart K d (ranks A)) (x : a.Slot → L), a.outer x = M →
    (∀ v, (a.gauge v).plane (a.gr x v) = A v) → RegularOver K (values M) x

theorem FreeMark.free (ha : FreeMark K M A) (a : Chart K d r) {x : a.Slot → L}
    (rA : ranks A = r) (hm : a.outer x = M)
    (hx : ∀ v, (a.gauge v).plane (a.gr x v) = A v) : AlgebraicIndependent K x := by
  subst r
  exact ha a x hm hx

end Block

theorem CutRegular.regular_mark [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]
    {A : Subspaces d L} {B : Subspaces d E} {M : Family d L} {N : Family d E}
    (s : CutRegular K M A) (k : keeps M A) (l : keeps N B)
    (ranks_eq : ranks A = ranks B) (fm : AlgebraicIndependent K (values M))
    (fn : AlgebraicIndependent K (values N)) (u : FreeMark K M A)
    (v : FreeMark K N B) : RegularMark K N B := by
  obtain ⟨a,X,Y,hx,hy⟩ := Block.Chart.common K ranks_eq (B := B) rfl
  have h := a.outer_fill k hx
  have j := a.outer_fill l hy
  have h' := u.free a ranks_eq h hx
  have j' := v a _ j hy
  have reg := s.regular_over a h' j' fm fn h j hx
  intro b y hy' hb
  exact Block.Chart.regular_change j hy hy' hb reg

namespace PacketChart

variable [Fintype ι] [CharZero K] {g : PacketChart K r}
    {ar : ι → Arrows n L} {X : g.Graphs L} {b : VectorZ ι n}

theorem free_marked_pair (q : Problem K ar r) {H P : Fiber ar r} (hx : g.packet X = H.val) :
    FreeMark K (g.restriction X ar) (g.insidePart X P.val) ∧
    FreeMark K (g.quotient X ar) (g.outsidePart X P.val) := by
  have keep : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  constructor
  · intro a x hm ha
    obtain ⟨c,y,hn,hc⟩ := (g.outsidePart_keeps keep P.property.1).pointed K
    exact (g.marked_pair q hx a x c y hm ha hn hc).comp Sum.inl Sum.inl_injective
  intro c y hn hc
  obtain ⟨a,x,hm,ha⟩ := (g.insidePart_keeps keep P.property.1).pointed K
  exact (g.marked_pair q hx a x c y hm ha hn hc).comp Sum.inr Sum.inr_injective

namespace DivisorAt

variable {P : Packet ι n L} (D : g.DivisorAt X ar b) (zero : euler r (dims ι n - r) = 0)
    (hp : preserved ar P) (rp : rk P = r)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0)

include D zero hp rp ext

theorem free_marks :
    FreeMark K (g.restriction X ar) (g.insidePart X P) ∧
    FreeMark K (g.quotient X ar) (g.outsidePart X P) := by
  constructor
  · intro a x hm ha
    obtain ⟨c,y,hn,hc⟩ := (g.outsidePart_keeps D.keep hp).pointed K
    exact (D.marked_independent zero hp rp ext a x c y hm ha hn hc).1
  intro c y hn hc
  obtain ⟨a,x,hm,ha⟩ := (g.insidePart_keeps D.keep hp).pointed K
  exact (D.marked_independent zero hp rp ext a x c y hm ha hn hc).2

variable [IsAlgClosed L]
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet X)) (hf : Fold ar (g.packet X))
    (gen : entryIdeal K (g.labels X ar) = Ideal.span {p}) (cp : attained ar P ≠ ⊤)

include ht h hf gen cp

/-- The window kills the marked subobject at each source. -/
theorem depends_inside
    (reg : Prime (plug K (Equiv.refl _) (values (g.restriction X ar)) p) ∨
      RegularMark K (g.restriction X ar) (g.insidePart X P)) :
    Depends (Equiv.refl _) true p (ranks (g.insidePart X P)) := by
  refine Depends.of_mark (g.insidePart_keeps D.keep hp) ?_
  intro a x hm ha
  obtain ⟨c,y,hn,hc⟩ := (g.outsidePart_keeps D.keep hp).pointed K
  exact D.projective_inside ht h hf gen zero hp rp cp ext a x c y hm ha hn hc
    (reg.imp_right fun s => s a x hm ha)

/-- The window lands in the marked subobject at each target. -/
theorem depends_outside
    (reg : Prime (plug K (Equiv.sumComm _ _) (values (g.quotient X ar)) p) ∨
      RegularMark K (g.quotient X ar) (g.outsidePart X P)) :
    Depends (Equiv.sumComm _ _) false p (ranks (g.outsidePart X P)) := by
  refine Depends.of_mark (g.outsidePart_keeps D.keep hp) ?_
  intro c y hn hc
  obtain ⟨a,x,hm,ha⟩ := (g.insidePart_keeps D.keep hp).pointed K
  exact D.projective_outside ht h hf gen zero hp rp cp ext a x c y hm ha hn hc
    (reg.imp_right fun s => s c y hn hc)

end DivisorAt
end PacketChart
end ThreePlane.Exchange
