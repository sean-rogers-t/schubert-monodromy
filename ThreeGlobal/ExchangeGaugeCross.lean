module

public import ThreeGlobal.ExchangeGaugeLift

/-!
# The crossing in common graph coordinates

The relative graph F identifies the image with the quotient by the
kernel. Three matrix identities provide both directions of the
identification without choosing a nonzero minor or inverting F.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block Matrix

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r i j : VectorZ ι n} {g : PacketChart K r} {X Y : g.Graphs L}
    {a : Chart K g.inside i} {c : Chart K g.outside j} {x : a.Slot → L} {y : c.Slot → L}
    {F : VertexMaps (c.size true) (a.size false) L}
    (h : g.RelativeGraph a x c y X (g.packet Y) F)

include h

theorem RelativeGraph.factor (v : ArmVertex ι n) :
    c.incl y v * c.retract v * g.crossing X Y v = g.crossing X Y v ∧
    F v * c.retract v * g.crossing X Y v = a.project x v := by
  have eq (w) : ∃ t, g.crossing X Y v *ᵥ w = c.incl y v *ᵥ t ∧
      a.project x v *ᵥ w = F v *ᵥ t := by
    have mem : g.inc Y v *ᵥ w ∈ g.packet Y v := by
      rw [← g.inc_range]
      exact ⟨w,rfl⟩
    obtain ⟨t,u,z⟩ := (h v _).mp mem
    rw [mulVec_mulVec _ (g.pull L v),g.pull_inc,one_mulVec] at z
    exact ⟨t,by rw [crossing,← mulVec_mulVec,u],z⟩
  constructor <;> apply Matrix.mulVec_injective <;> funext w
  · obtain ⟨t,u,_⟩ := eq w
    rw [← mulVec_mulVec,← mulVec_mulVec,u,mulVec_mulVec _ (c.retract v),
      c.retract_incl,one_mulVec]
  obtain ⟨t,u,z⟩ := eq w
  rw [← mulVec_mulVec,← mulVec_mulVec,u,mulVec_mulVec _ (c.retract v),
    c.retract_incl,one_mulVec,z]

theorem RelativeGraph.section (v : ArmVertex ι n) :
    g.crossing X Y v * a.push v * F v = c.incl y v := by
  apply Matrix.mulVec_injective
  funext w
  let t := F v *ᵥ w
  let u := a.push (L := L) v *ᵥ t
  let z := g.inc X v *ᵥ u + g.push L v *ᵥ c.incl y v *ᵥ w
  have proj : g.proj X v *ᵥ z = c.incl y v *ᵥ w := by
    rw [show z = _ from rfl,mulVec_add,mulVec_mulVec,g.proj_inc,zero_mulVec,
      mulVec_mulVec,g.proj_push,one_mulVec,zero_add]
  have pull : g.pull L v *ᵥ z = u := by
    rw [show z = _ from rfl,mulVec_add,mulVec_mulVec,g.pull_inc,one_mulVec,
      mulVec_mulVec,g.pull_push,zero_mulVec,add_zero]
  have mem : z ∈ g.packet Y v := by
    apply (h v z).mpr
    refine ⟨w,proj,?_⟩
    rw [pull,show u = _ from rfl,mulVec_mulVec,a.project_push,one_mulVec]
  rw [← g.inc_range] at mem
  obtain ⟨b,hb⟩ := mem
  have hb' := congrArg (fun p => g.pull L v *ᵥ p) hb
  rw [mulVecLin_apply,mulVec_mulVec,g.pull_inc,one_mulVec,pull] at hb'
  rw [mulVecLin_apply,hb'] at hb
  rw [← mulVec_mulVec,← mulVec_mulVec,crossing,← mulVec_mulVec]
  exact (congrArg (fun p => g.proj X v *ᵥ p) hb).trans proj

theorem RelativeGraph.cofactor (v : ArmVertex ι n) :
    g.crossing X Y v * a.push v * a.project x v = g.crossing X Y v := by
  rw [← (h.factor v).2,← Matrix.mul_assoc,← Matrix.mul_assoc,h.section,(h.factor v).1]

end ThreePlane.Exchange.PacketChart
