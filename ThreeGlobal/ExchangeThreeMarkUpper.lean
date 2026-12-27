module

public import ThreeGlobal.ExchangeThreeMarkHom
import Mathlib.Algebra.CharZero.Infinite

/-!
# Transport through the generic quotient of a balanced packet

For a least upper cut at H, one vanishing Hom test suffices to force
containment in that cut for every subobject whose projection modulo H
has the same dimension vector. No freedom condition is imposed on
either mark itself.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {A B C D : Packet ι n L}
    {r t b : VectorZ ι n} {X Y Z U V W : Fiber ar r}

open Block PacketChart Triple Obstruction

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Upper.test (q : Problem K ar r) {H : Fiber ar r}
    (cut : Upper ar H.val t C) (ha : preserved ar A) (hb : preserved ar B)
    (size : rk A - rk (A ⊓ H.val) = rk B - rk (B ⊓ H.val))
    (zero : HomZero ar ⊥ A C ⊤) : B ≤ C := by
  obtain ⟨g,P,_,he,_⟩ := PacketChart.common K H.property.2 H.property.2
  have keep : preserved ar (g.packet P) := he.symm ▸ H.property.1
  have hcut : Upper ar (g.packet P) t C := he.symm ▸ cut
  have free := g.free_labels q ((rk_nonneg _).trans_eq H.property.2) keep
  let M := g.quotient P ar
  have hi : AlgebraicIndependent K (values M) := free.comp Sum.inr Sum.inr_injective
  obtain ⟨c,z,hm,hc⟩ := (g.above_keeps keep cut.keep).pointed K
  obtain ⟨l⟩ := lift_of_fixed hi (upper_fixed keep hcut) c z hm hc
  have ranks : Block.ranks (g.outsidePart P A) = Block.ranks (g.outsidePart P B) := by
    rw [g.outsidePart_ranks,g.outsidePart_ranks,he,size]
  obtain ⟨a,F,G,hf,hg⟩ := Block.Chart.common K ranks (B := g.outsidePart P B) rfl
  let x := a.fill F M
  let y := a.fill G M
  have hx : a.outer x = M := a.outer_fill (g.above_keeps keep ha) hf
  have hy : a.outer y = M := a.outer_fill (g.above_keeps keep hb) hg
  have inter : Intertwines M (c.family z false) (c.project z) := by
    intro e
    dsimp only [M]
    rw [← hm,c.project_move]
  have eq := transfer a hi l inter x y hx hy
    (relative_zero keep hcut.le zero a x c z hx hf hm hc)
  intro v w hw
  rw [← g.recover_above hcut.le v,Submodule.mem_comap,← hc,← c.project_kernel,
    LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply]
  have mem : g.proj P v *ᵥ w ∈ (a.incl y v).mulVecLin.range := by
    rw [a.incl_range,show (a.gauge v).plane (a.gr y v) = _ from hg v]
    exact ⟨w,hw,rfl⟩
  obtain ⟨u,hu⟩ := mem
  rw [mulVecLin_apply] at hu
  rw [← hu,mulVec_mulVec,eq,Matrix.zero_mulVec]

end ThreePlane.Exchange
