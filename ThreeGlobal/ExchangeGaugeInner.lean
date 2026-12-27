module

public import ThreeGlobal.ExchangeGaugeFreeze

/-!
# Moving the first restriction while freezing the other

Varying a restriction by W killing the intersection can be compensated
in the upper corner of the extension by −retract W push F. The other
restriction is then fixed in both rows of its split frame.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart.RelativeGraph

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block Block.Chart Matrix
open scoped Classical

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r i j : VectorZ ι n} {g : PacketChart K r} {X Y : g.Graphs L}
    {a : Chart K g.inside i} {c : Chart K g.outside j} {x : a.Slot → L} {y : c.Slot → L}
    {F : VertexMaps (c.size true) (a.size false) L}
    {ar : ι → Arrows n L} {δ : Derivation K L L}
    (h : g.RelativeGraph a x c y X (g.packet Y) F)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))

include h hx hy

theorem first_row (e : ArmArrow ι n) :
    a.retract (L := L) (armTarget e) * g.restriction Y ar e =
      a.retract (armTarget e) * g.restriction X ar e +
        (a.retract (armTarget e) * g.extensionBlock X ar e * c.incl y (armSource e)) *
          (c.retract (armSource e) * g.crossing X Y (armSource e)) := by
  rw [inner_shift hx hy,Matrix.mul_add,← Matrix.mul_assoc (_ * _ * _) (c.retract _),
    Matrix.mul_assoc (_ * _) (c.incl y _),Matrix.mul_assoc (_ * _) (_ * _),
    (h.factor _).1,Matrix.mul_assoc]

theorem freeze_inner [Fintype ι] [CharZero K]
    (hm : a.outer x = g.restriction X ar) (hn : c.outer y = g.quotient X ar)
    (free : AlgebraicIndependent K x)
    (flex : a.Flexible c x y (g.extensionBlock X ar) F) :
    a.Freeze true x (g.restriction Y ar) := by
  intro i hi
  obtain ⟨W,rate,kill⟩ := a.velocity_inside free hi
  let R : ArrowMaps (c.size true) (a.size true) L := fun e => -(a.retract (armTarget e) * W e * a.push (armSource e) * F (armSource e))
  obtain ⟨δ,dx,dy,df,dr,_⟩ := flex.lift (Pi.single i 1) 0
    (fun k => Pi.single_eq_of_ne (hi.2 k) _) (fun _ => rfl) R 0
  have x0 (j) : δ (x (.inl j)) = 0 := (dx _).trans (Pi.single_eq_of_ne (hi.1 j) _)
  have y0 (j) : δ (y (.inl j)) = 0 := dy _
  have dc := h.fixed x0 y0 df
  refine ⟨δ,dx,fun e => ?_⟩
  let s := armSource e
  let t := armTarget e
  have dm : (g.restriction X ar e).map δ = W e := by rw [← hm,change_outer dx rate]
  have dn : (g.quotient X ar e).map δ = 0 := by rw [← hn,zero_outer dy]
  have lower : a.project x t * (g.restriction Y ar e).map δ = 0 := by
    have k := congrArg (fun A => Matrix.map A δ) (g.crossing_intertwines hx hy e)
    simp only [rate_product,dc,dn,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at k
    rw [← (h.factor t).2,Matrix.mul_assoc,k,Matrix.mul_zero]
  have vanish : W e * a.incl x s = 0 := by
    apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec,zero_mulVec]
    apply kill
    rw [← a.incl_range]
    exact ⟨u,rfl⟩
  have effect : W e * a.push s * a.project x s = W e := by
    have k := congrArg (fun A => W e * A) (a.incl_project x s)
    rwa [Matrix.mul_add,← Matrix.mul_assoc,vanish,Matrix.zero_mul,zero_add,
      ← Matrix.mul_assoc,Matrix.mul_one] at k
  have upper : a.retract (L := L) t * (g.restriction Y ar e).map δ = 0 := by
    have k := congrArg (fun A => Matrix.map A δ) (h.first_row hx hy e)
    have r0 := (fixed_frame x0 (armTarget e)).2.2.1
    have r1 := (fixed_frame y0 (armSource e)).2.2.1
    rw [Matrix.map_add _ (map_add δ),rate_product,rate_product,rate_product,dr,
      rate_product (A := c.retract _)] at k
    simp only [r0,r1,dc,dm,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at k
    rw [k,show R e = _ from rfl,Matrix.neg_mul,Matrix.mul_assoc (_ * _ * _),
      ← Matrix.mul_assoc (F _),(h.factor _).2,Matrix.mul_assoc (a.retract _),
      Matrix.mul_assoc (a.retract _),effect,add_neg_cancel]
  have k := congrArg (fun A => A * (g.restriction Y ar e).map δ) (a.incl_project x t)
  rw [Matrix.add_mul,Matrix.mul_assoc,upper,Matrix.mul_zero,Matrix.mul_assoc,lower,
    Matrix.mul_zero,add_zero,Matrix.one_mul] at k
  exact k.symm

end ThreePlane.Exchange.PacketChart.RelativeGraph
