module

public import ThreeGlobal.ExchangeOrientationVelocity
public import ThreeGlobal.ExchangeOrientationMarked
public import ThreeGlobal.ExchangeOrientationRegular

/-!
# Projective comparison at a critical pair

One of the two inputs is required on the chosen side: primality
after substituting the tested block, or regularity of the mark.
There is no separate assumption of independence of the markings
or of the requisite height over a marked field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block CutField MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {r b : VectorZ ι n} {ar : ι → Arrows n L}
    {g : PacketChart K r} {X : g.Graphs L} {P : Packet ι n L}
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}

/-- Projective dependence with the graph and the indicated block
fixed, stated even at points of indeterminacy. -/
def Block.Chart.Agrees {d : ArmVertex ι n → ℕ} (a : Block.Chart K d r)
    {J T : Type} (e : J ≃ Block.Index d ⊕ T) (w : Bool) (q : MvPolynomial J K) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] (u v : a.Slot → E),
    (∀ j ∉ a.discard w, u j = v j) → ∀ i j : T →₀ ℕ,
    (plug K e (values (a.outer u)) q).coeff i * (plug K e (values (a.outer v)) q).coeff j =
    (plug K e (values (a.outer v)) q).coeff i * (plug K e (values (a.outer u)) q).coeff j

namespace Block.Chart

variable {d : ArmVertex ι n → ℕ} (a : Block.Chart K d r)
    {J T : Type} (e : J ≃ Block.Index d ⊕ T) (w : Bool)

theorem coeff_outer (x : a.Slot → L) (q : MvPolynomial J K) (i : T →₀ ℕ) :
    (plug K e (values (a.outer x)) q).coeff i =
      aeval x ((separate e a.polynomials q).coeff i) := by
  rw [← separate_val e a.polynomials q (a.eval_outer x),coeff_map,coeff_map,chart_val]

variable [CharZero K] [IsAlgClosed L] [Fintype J]

theorem agrees {x : a.Slot → L} {M : Family d L}
    {y : T → L} {q : MvPolynomial J K}
    (hi : AlgebraicIndependent K x)
    (hm : a.outer x = M)
    (rel : entryIdeal K (Sum.elim (values M) y ∘ e) = Ideal.span {q})
    (mix : ∃ j, e.symm (.inr j) ∈ q.vars)
    (reg : Prime (plug K e (values M) q) ∨ RegularOver K (values M) x)
    (bound : (entryIdeal (coordField K x) y).height ≤ 1)
    (vanish : ∀ i ∈ a.discard w, Incidence.gradient (Sum.elim (values M) y ∘ e) q
      (Sum.elim (fun k => aeval x (pderiv i (a.polynomials k))) 0 ∘ e) = 0) :
    a.Agrees e w q := by
  intro E _ _ u v same i j
  rw [coeff_outer,coeff_outer,coeff_outer,coeff_outer]
  have ne : plug K e (values M) q ≠ 0 := by
    obtain ⟨s,hs⟩ := mix
    have h : eval y (pderiv s (plug K e (values M) q)) ≠ 0 := by
      rw [deriv_plug,eval_plug]
      exact Incidence.partial_ne rel hs
    exact fun z => h (by rw [z,map_zero,map_zero])
  exact projective e a.polynomials hi ((a.eval_outer x).trans (congrArg values hm))
    rel ne (reg.imp_right fun h => ⟨a.coordField_le hm,h⟩) bound vanish same i j

end Block.Chart

namespace PacketChart.DivisorAt
variable [Fintype ι] [CharZero K] [IsAlgClosed L]
    (D : g.DivisorAt X ar b)
    (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet X)) (hf : Fold ar (g.packet X))
    (gen : entryIdeal K (g.labels X ar) = Ideal.span {p})
    (zero : euler r (dims ι n - r) = 0)
    (hp : preserved ar P) (rp : rk P = r) (cp : attained ar P ≠ ⊤)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0)
    (a : Block.Chart K g.inside (ranks (g.insidePart X P))) (x : a.Slot → L)
    (c : Block.Chart K g.outside (ranks (g.outsidePart X P))) (y : c.Slot → L)
    (hm : a.outer x = g.restriction X ar)
    (ha : ∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v)
    (hn : c.outer y = g.quotient X ar)
    (hc : ∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v)

omit [Fintype ι] [CharZero K] [IsAlgClosed L] in
include D gen in
theorem both_vars :
    (∃ i, Sum.inl i ∈ p.vars) ∧ (∃ i, Sum.inr i ∈ p.vars) := by
  have nz : p ≠ 0 := fun v => Ideal.ne_bot_of_height_eq_one D.divisor.height
    (gen.trans (Ideal.span_singleton_eq_bot.mpr v))
  exact mixed_variables D.divisor.left D.divisor.right nz (by
    change p ∈ entryIdeal K (g.labels X ar)
    rw [gen,Ideal.mem_span_singleton])

include D ht h hf gen zero hp rp cp ext hm ha hn hc

theorem projective_inside
    (reg : Prime (plug K (Equiv.refl _) (values (g.restriction X ar)) p) ∨
      RegularOver K (values (g.restriction X ar)) x) :
    a.Agrees (Equiv.refl _) true p := by
  obtain ⟨⟨hx,_⟩,bound,_⟩ := D.marked_data zero hp rp ext a x c y hm ha hn hc
  refine a.agrees (Equiv.refl _) true (y := values (g.quotient X ar)) hx hm gen
    (D.both_vars gen).2 reg bound ?_
  intro i hi
  obtain ⟨Y,w,kill⟩ := a.velocity_inside hx hi
  rw [← funext w]
  exact g.gradient_vanish ht h hf D gen hp cp (Y := Y) (T := 0)
    (fun b z hz => kill b z (by rw [ha]; exact hz))
    (fun b z => by rw [Pi.zero_apply,Matrix.zero_mulVec]; exact Submodule.zero_mem _)

theorem projective_outside
    (reg : Prime (plug K (Equiv.sumComm _ _) (values (g.quotient X ar)) p) ∨
      RegularOver K (values (g.quotient X ar)) y) :
    c.Agrees (Equiv.sumComm _ _) false p := by
  obtain ⟨⟨_,hy⟩,_,bound⟩ := D.marked_data zero hp rp ext a x c y hm ha hn hc
  have eq : Sum.elim (values (g.quotient X ar)) (values (g.restriction X ar)) ∘
      (Equiv.sumComm _ _) = g.labels X ar := by
    funext i
    cases i <;> rfl
  refine c.agrees (Equiv.sumComm _ _) false hy hn (y := values (g.restriction X ar))
    (by rw [eq]; exact gen) (D.both_vars gen).1 reg bound ?_
  intro i hi
  obtain ⟨Y,w,land⟩ := c.velocity_outside hy hi
  rw [eq,← funext w]
  have e : Sum.elim (values Y) (0 : Block.Index g.inside → L) ∘ (Equiv.sumComm _ _) =
      Sum.elim (Block.values (d := g.inside) (L := L) 0) (values Y) := by
    funext j
    cases j <;> rfl
  rw [e]
  exact g.gradient_vanish ht h hf D gen hp cp (Y := 0) (T := Y)
    (fun b z _ => by rw [Pi.zero_apply,Matrix.zero_mulVec])
    (fun b z => by have l := land b z; rw [hc] at l; exact l)

end PacketChart.DivisorAt

end ThreePlane.Exchange
