module

public import ThreeGlobal.ExchangeGaugeCross

/-!
# Moving from one graph to another

The crossing controls both the restriction and the quotient changes.
Holding the relative graph and the cut bases fixed freezes the crossing
itself.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block Block.Chart Matrix

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r i j : VectorZ ι n} {g : PacketChart K r} {X Y : g.Graphs L}
    {a : Chart K g.inside i} {c : Chart K g.outside j} {x : a.Slot → L} {y : c.Slot → L}
    {F : VertexMaps (c.size true) (a.size false) L}
    {ar : ι → Arrows n L} {δ : Derivation K L L}

theorem RelativeGraph.fixed (h : g.RelativeGraph a x c y X (g.packet Y) F)
    (hx : ∀ i, δ (x (.inl i)) = 0) (hy : ∀ i, δ (y (.inl i)) = 0)
    (hf : ∀ v, (F v).map δ = 0) (v : ArmVertex ι n) :
    (g.crossing X Y v).map δ = 0 := by
  obtain ⟨u,z⟩ := h.factor v
  have e := congrArg (fun A => Matrix.map A δ) u
  have k := congrArg (fun A => Matrix.map A δ) z
  obtain ⟨_,px,_⟩ := fixed_frame hx v
  obtain ⟨iy,_,ry,_⟩ := fixed_frame hy v
  simp only [rate_product,hf,px,ry,iy,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] at e k
  rw [← e,← h.section v,Matrix.mul_assoc (_ * a.push _),Matrix.mul_assoc]
  rw [k,Matrix.mul_zero]

variable (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))

include hx hy

theorem inner_shift (e : ArmArrow ι n) :
    g.restriction Y ar e = g.restriction X ar e +
      g.extensionBlock X ar e * g.crossing X Y (armSource e) := by
  have k := congrArg (fun A => A * g.inc Y (armSource e)) (g.pull_arrow hx e)
  rw [Matrix.mul_assoc,g.restriction_commutes hy,← Matrix.mul_assoc,g.pull_inc,Matrix.one_mul,
    Matrix.add_mul,Matrix.mul_assoc,g.pull_inc,Matrix.mul_one,Matrix.mul_assoc] at k
  exact k

theorem outer_shift (e : ArmArrow ι n) :
    g.quotient X ar e = g.crossing X Y (armTarget e) * g.extensionBlock X ar e +
      g.quotient Y ar e := by
  have k := congrArg (fun A => g.proj X (armTarget e) * A) (g.push_arrow hy e)
  rw [← Matrix.mul_assoc,g.quotient_commutes hx,Matrix.mul_assoc,g.proj_push,Matrix.mul_one,
    Matrix.mul_add,← Matrix.mul_assoc (g.proj X _) (g.push L _),g.proj_push,Matrix.one_mul,
    ← Matrix.mul_assoc,← g.extension_as_matrix Y,g.extension_as_matrix X] at k
  exact k

theorem outer_intertwines : Intertwines (g.restriction X ar) (g.quotient Y ar) (g.crossing X Y) := by
  intro e
  have k := g.crossing_intertwines hx hy e
  rw [inner_shift hx hy,outer_shift hx hy,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,add_comm] at k
  exact add_left_cancel k

end ThreePlane.Exchange.PacketChart
