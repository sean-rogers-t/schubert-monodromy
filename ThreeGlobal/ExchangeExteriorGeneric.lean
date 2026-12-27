module

public import ThreeGlobal.ExchangeExteriorFrame
import Mathlib.Algebra.CharZero.Infinite

/-!
# An independent pair with the required intersection and exterior sizes
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {s t : ArmVertex ι n → ℕ}

namespace PacketChart

variable [Fintype ι] [CharZero K]

omit [Fintype ι] in
private theorem same_size {s t : ArmVertex ι n → ℕ} (h : asInt s = asInt t) : s = t :=
  funext fun v => Int.ofNat_inj.mp (congrFun h v)

theorem ordinary_exterior (q : Problem K u r) (Y Z : Fiber u r)
    (ha : asInt s = rk (Y.val ⊓ Z.val)) (hd : asInt t = dims ι n - rk (Y.val ⊔ Z.val)) :
    ∃ (A : Block.Family s E) (D : Block.Family t E), Perp A D ∧
      AlgebraicIndependent K (Sum.elim (values A) (values D)) := by
  obtain ⟨g,X,_,hx,_⟩ := PacketChart.common K Y.property.2 Y.property.2
  have keep : preserved u (g.packet X) := hx.symm ▸ Y.property.1
  let I := g.insidePart X Z.val
  let W := g.outsidePart X Z.val
  obtain ⟨a,B,_,hb,_⟩ := Chart.common K (A := I) (B := I) rfl rfl
  obtain ⟨c,F,_,hf,_⟩ := Chart.common K (A := W) (B := W) rfl rfl
  let x := a.fill B (g.restriction X u)
  let y := c.fill F (g.quotient X u)
  have hm : a.outer x = g.restriction X u :=
    a.outer_fill (g.insidePart_keeps keep Z.property.1) hb
  have hn : c.outer y = g.quotient X u :=
    c.outer_fill (g.outsidePart_keeps keep Z.property.1) hf
  have free := g.marked_pair q (P := Z) hx a x c y hm hb hn hf
  have geom := exterior (P := Z.val) keep hm hb hn hf
  obtain ⟨hi,hw⟩ := exterior_sizes X Z.val a c
  rw [hx] at hi hw
  have hs := same_size (ha.trans hi.symm)
  have ht := same_size (hd.trans hw.symm)
  subst s t
  refine ⟨a.family x true,c.family y false,?_,a.two_generic c free true false⟩
  apply perp_of_onto
  · rw [hi,hw]
    exact pair_zero q.free (Y.balanced q.zero) (Z.balanced q.zero)
  exact geom.onto (solves_mixed q.free keep inf_le_left le_sup_left)

end PacketChart

end ThreePlane.Exchange
