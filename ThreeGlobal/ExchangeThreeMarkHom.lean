module

public import ThreeGlobal.ExchangeThreeMarkFixed

/-!
# From ambient subquotients to the actual marked Hom test

The source mark is the image of a packet under the quotient map.
No injectivity of that map on the source is required.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

variable {r s t : VectorZ ι n} {g : PacketChart K r} {X : g.Graphs L}
    {ar : ι → Arrows n L} {A J : Packet ι n L}

theorem relative_zero (keep : preserved ar (g.packet X))
    (le : g.packet X ≤ J) (hz : HomZero ar ⊥ A J ⊤)
    (a : Block.Chart K g.outside s) (x : a.Slot → L)
    (c : Block.Chart K g.outside t) (z : c.Slot → L)
    (hx : a.outer x = g.quotient X ar)
    (ha : ∀ v, (a.gauge v).plane (a.gr x v) = g.above X A v)
    (hm : c.outer z = g.quotient X ar)
    (hc : ∀ v, (c.gauge v).plane (c.gr z v) = g.above X J v)
    (B : VertexMaps (a.size true) (c.size false) L)
    (hb : Intertwines (a.family x true) (c.family z false) B) : B = 0 := by
  let D := fun v => c.project z v * g.proj X v
  let T : Changes ι n L := fun v =>
    g.push L v * (c.push v * (B v * (a.retract v * g.proj X v)))
  have ker (v) : (D v).mulVecLin.ker = J v := by
    rw [show D v = _ from rfl,mulVecLin_mul,LinearMap.ker_comp,c.project_kernel,hc,
      g.recover_above le]
  have moves (e) : D (armTarget e) * matrixOf ar e = c.family z false e * D (armSource e) := by
    dsimp only [D]
    rw [Matrix.mul_assoc,g.quotient_commutes keep,← hm,← Matrix.mul_assoc,c.project_move,
      Matrix.mul_assoc]
  have acts (v) (w u) (h : g.proj X v *ᵥ w = a.incl x v *ᵥ u) :
      D v *ᵥ (T v *ᵥ w) = B v *ᵥ u := by
    dsimp only [D,T]
    rw [mulVec_mulVec,Matrix.mul_assoc,← Matrix.mul_assoc (g.proj X v),g.proj_push,
      Matrix.one_mul,← Matrix.mul_assoc,c.project_push,Matrix.one_mul,← mulVec_mulVec,
      ← mulVec_mulVec,h,mulVec_mulVec u,a.retract_incl,one_mulVec]
  have induced : ∀ v, T v ∈ stable (A v) (J v) := by
    apply hz T (fun v w hw => by
      change w = 0 at hw
      rw [hw,Matrix.mulVec_zero]
      exact (J v).zero_mem) (fun _ _ _ => Submodule.mem_top)
    intro e w hw
    have mem : g.proj X (armSource e) *ᵥ w ∈ (a.incl x (armSource e)).mulVecLin.range := by
      rw [a.incl_range,ha]
      exact ⟨w,hw,rfl⟩
    obtain ⟨u,hu⟩ := mem
    rw [mulVecLin_apply] at hu
    have via : g.proj X (armTarget e) *ᵥ (matrixOf ar e *ᵥ w) =
        a.incl x (armTarget e) *ᵥ (a.family x true e *ᵥ u) := by
      rw [mulVec_mulVec,g.quotient_commutes keep,← mulVec_mulVec,← hu,← hx,
        mulVec_mulVec,a.incl_move,mulVec_mulVec]
    rw [← ker,LinearMap.mem_ker,mulVecLin_apply,deltaAt,Matrix.sub_mulVec,← mulVec_mulVec w,
      ← mulVec_mulVec w,Matrix.mulVec_sub,acts _ _ _ via,mulVec_mulVec _ (D _),moves,
      ← mulVec_mulVec _ (c.family z false e),acts _ _ _ hu.symm,mulVec_mulVec,hb,mulVec_mulVec,sub_self]
  funext v
  apply Matrix.mulVec_injective
  funext u
  have im : a.incl x v *ᵥ u ∈ g.above X A v := by
    rw [← ha,← a.incl_range]
    exact ⟨u,rfl⟩
  obtain ⟨w,hw,eq⟩ := im
  have test := induced v w hw
  rw [← ker,LinearMap.mem_ker,mulVecLin_apply,acts _ _ _ eq] at test
  rw [Pi.zero_apply,Matrix.zero_mulVec]
  exact test

end ThreePlane.Exchange.Triple
