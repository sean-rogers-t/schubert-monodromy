module

public import ThreeGlobal.ExchangeGaugeInner

/-!
# Moving the first quotient while freezing the other

Varying a quotient by W landing in the common image can be compensated
in the lower corner of the extension by F retract W push. The other
quotient is then fixed in both columns of its split frame.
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

theorem last_column (e : ArmArrow ι n) :
    g.quotient X ar e * c.push (armSource e) =
      (g.crossing X Y (armTarget e) * a.push (armTarget e)) *
        (a.project x (armTarget e) * g.extensionBlock X ar e * c.push (armSource e)) +
      g.quotient Y ar e * c.push (armSource e) := by
  rw [outer_shift hx hy,Matrix.add_mul,← Matrix.mul_assoc (_ * _) (_ * _),
    ← Matrix.mul_assoc (_ * _) (a.project x _),h.cofactor]

theorem freeze_outer [Fintype ι] [CharZero K]
    (hm : a.outer x = g.restriction X ar) (hn : c.outer y = g.quotient X ar)
    (free : AlgebraicIndependent K y)
    (flex : a.Flexible c x y (g.extensionBlock X ar) F) :
    c.Freeze false y (g.quotient Y ar) := by
  intro i hi
  obtain ⟨W,rate,land⟩ := c.velocity_outside free hi
  let S : ArrowMaps (c.size false) (a.size false) L := fun e =>
    F (armTarget e) * c.retract (armTarget e) * W e * c.push (armSource e)
  obtain ⟨δ,dx,dy,df,_,ds⟩ := flex.lift 0 (Pi.single i 1)
    (fun _ => rfl) (fun k => Pi.single_eq_of_ne (hi.2 k) _) 0 S
  have x0 (j) : δ (x (.inl j)) = 0 := dx _
  have y0 (j) : δ (y (.inl j)) = 0 := (dy _).trans (Pi.single_eq_of_ne (hi.1 j) _)
  have dc := h.fixed x0 y0 df
  refine ⟨δ,dy,fun e => ?_⟩
  let s := armSource e
  let t := armTarget e
  have dm : (g.restriction X ar e).map δ = 0 := by rw [← hm,zero_outer dx]
  have dn : (g.quotient X ar e).map δ = W e := by rw [← hn,change_outer dy rate]
  have left : (g.quotient Y ar e).map δ * c.incl y s = 0 := by
    have k := congrArg (fun A => Matrix.map A δ) (outer_intertwines hx hy e)
    simp only [rate_product,dc,dm,Matrix.zero_mul,Matrix.mul_zero,add_zero] at k
    rw [← h.section s,← Matrix.mul_assoc,← Matrix.mul_assoc,← k,Matrix.zero_mul,Matrix.zero_mul]
  have vanish : c.project y t * W e = 0 := by
    apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec,zero_mulVec]
    have z := land e u
    rw [← c.project_kernel,LinearMap.mem_ker,mulVecLin_apply] at z
    exact z
  have effect : c.incl y t * c.retract t * W e = W e := by
    have k := congrArg (fun A => A * W e) (c.incl_project y t)
    rwa [Matrix.add_mul,Matrix.mul_assoc (c.push (L := L) _),vanish,Matrix.mul_zero,add_zero,
      Matrix.one_mul] at k
  have right : (g.quotient Y ar e).map δ * c.push (L := L) s = 0 := by
    have k := congrArg (fun A => Matrix.map A δ) (h.last_column hx hy e)
    have p0 := (fixed_frame x0 (armTarget e)).2.2.2
    have p1 := (fixed_frame y0 (armSource e)).2.2.2
    rw [Matrix.map_add _ (map_add δ),rate_product,rate_product,rate_product,ds,
      rate_product (A := g.quotient Y ar e)] at k
    simp only [p0,p1,dc,dn,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at k
    rw [show S e = _ from rfl,← Matrix.mul_assoc (_ * _) (_ * _ * _),
      ← Matrix.mul_assoc (_ * _) (_ * _),← Matrix.mul_assoc (_ * _) (F _),h.section,effect] at k
    exact add_left_cancel (k.symm.trans (add_zero _).symm)
  have k := congrArg (fun A => (g.quotient Y ar e).map δ * A) (c.incl_project y s)
  rw [Matrix.mul_add,← Matrix.mul_assoc,left,Matrix.zero_mul,← Matrix.mul_assoc,right,
    Matrix.zero_mul,add_zero,Matrix.mul_one] at k
  exact k.symm

end ThreePlane.Exchange.PacketChart.RelativeGraph
