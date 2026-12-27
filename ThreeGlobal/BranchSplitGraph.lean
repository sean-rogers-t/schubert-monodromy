module

public import ThreeGlobal.BranchSplitFrame

/-!
# A packet in a split extension

For a second packet P the image B in the quotient has a linear lift
to P. Projecting that lift to the marked packet modulo the intersection
A gives a graph F. This graph and the two cuts characterize P.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix Module ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine
open Obstruction Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {t r s : VectorZ ι n} {ar : ι → Arrows n L}
    {P : Packet ι n L}

namespace PacketChart

variable (g : PacketChart K t) {X : g.Graphs L}
    (a : Chart K g.inside r) (x : a.Slot → L)
    (b : Chart K g.outside s) (y : b.Slot → L)

/-- Fix projection to B and specify the first coordinate modulo A. -/
def RelativeGraph (X : g.Graphs L) (P : Packet ι n L)
    (F : VertexMaps (b.size true) (a.size false) L) : Prop :=
  ∀ v z, z ∈ P v ↔ ∃ w, g.proj X v *ᵥ z = b.incl y v *ᵥ w ∧
    a.project x v *ᵥ g.pull L v *ᵥ z = F v *ᵥ w

theorem lift_columns
    (hB : ∀ v, (b.gauge v).plane (b.gr y v) = g.outsidePart X P v) (v) :
    ∃ H : Matrix (Fin (armDim v)) (Fin (b.size true v)) L,
      g.proj X v * H = b.incl y v ∧ ∀ w, H *ᵥ w ∈ P v := by
  have lift (j : Fin (b.size true v)) : ∃ z ∈ P v, g.proj X v *ᵥ z = (b.incl y v).col j := by
    have h : (b.incl y v).col j ∈ g.outsidePart X P v := by
      rw [← hB,← b.incl_range,range_mulVecLin]
      exact Submodule.subset_span (Set.mem_range_self _)
    exact h
  choose k hk ek using lift
  let H := Matrix.of fun i j => k j i
  refine ⟨H,?_,?_⟩
  · ext i j
    exact congrFun (ek j) i
  have le : H.mulVecLin.range ≤ P v := by
    rw [range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hk j
  exact fun w => le ⟨w,rfl⟩

theorem in_kernel_iff
    (hA : ∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v)
    (v) (z) (hz : g.proj X v *ᵥ z = 0) :
    z ∈ P v ↔ a.project x v *ᵥ g.pull L v *ᵥ z = 0 := by
  have e : g.inc X v *ᵥ g.pull L v *ᵥ z = z := by
    have h := congrArg (fun M => M *ᵥ z) (g.total X v)
    rw [Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz,Matrix.mulVec_zero,
      add_zero,one_mulVec] at h
    exact h
  change _ ↔ g.pull L v *ᵥ z ∈ (a.project x v).mulVecLin.ker
  rw [a.project_kernel,hA,insidePart,below,Submodule.mem_comap,mulVecLin_apply,e]

theorem graph_exists (hA : ∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v)
    (hB : ∀ v, (b.gauge v).plane (b.gr y v) = g.outsidePart X P v) :
    ∃ F : VertexMaps (b.size true) (a.size false) L, g.RelativeGraph a x b y X P F := by
  choose H eH hH using g.lift_columns b y hB
  let F := fun v => a.project x v * g.pull L v * H v
  have iff (v) (z) (w) (e : g.proj X v *ᵥ z = b.incl y v *ᵥ w) :
      z ∈ P v ↔ a.project x v *ᵥ g.pull L v *ᵥ z = F v *ᵥ w := by
    have h : g.proj X v *ᵥ (z - H v *ᵥ w) = 0 := by
      rw [Matrix.mulVec_sub,e,mulVec_mulVec,eH,sub_self]
    rw [← (P v).sub_mem_iff_left (hH v w),g.in_kernel_iff a x hA v _ h,
      Matrix.mulVec_sub,Matrix.mulVec_sub,sub_eq_zero,show F v = _ from rfl,
      ← mulVec_mulVec,← mulVec_mulVec]
  refine ⟨F,fun v z => ⟨fun hz => ?_,fun ⟨w,e,e'⟩ => (iff v z w e).mpr e'⟩⟩
  have h : g.proj X v *ᵥ z ∈ g.outsidePart X P v := ⟨z,hz,rfl⟩
  rw [← hB,← b.incl_range] at h
  obtain ⟨w,ew⟩ := h
  exact ⟨w,ew.symm,(iff v z w ew.symm).mp hz⟩

theorem graph_coordinate {F : VertexMaps (b.size true) (a.size false) L}
    (h : g.RelativeGraph a x b y X P F)
    (v) (z) (hz : z ∈ P v) (w) (e : g.proj X v *ᵥ z = b.incl y v *ᵥ w) :
    a.project x v *ᵥ g.pull L v *ᵥ z = F v *ᵥ w := by
  obtain ⟨u,eu,eq⟩ := (h v z).mp hz
  have hw := congrArg (fun t => b.retract v *ᵥ t) (eu.symm.trans e)
  rw [mulVec_mulVec,mulVec_mulVec,b.retract_incl,one_mulVec,one_mulVec] at hw
  rw [← hw,eq]

theorem forced_corner (hx : preserved ar (g.packet X)) (hp : preserved ar P)
    (hM : a.outer x = g.restriction X ar)
    (hN : b.outer y = g.quotient X ar)
    (hB : ∀ v, (b.gauge v).plane (b.gr y v) = g.outsidePart X P v)
    {F : VertexMaps (b.size true) (a.size false) L} (h : g.RelativeGraph a x b y X P F)
    (e : ArmArrow ι n) :
    a.project x (armTarget e) * g.extensionBlock X ar e * b.incl y (armSource e) =
      F (armTarget e) * b.family y true e - a.family x false e * F (armSource e) := by
  obtain ⟨H,eh,hh⟩ := g.lift_columns b y hB (armSource e)
  have source : a.project x (armSource e) * g.pull L (armSource e) * H = F (armSource e) := by
    apply Matrix.mulVec_injective
    funext w
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact g.graph_coordinate a x b y h _ _ (hh w) w (by rw [mulVec_mulVec,eh])
  have target : a.project x (armTarget e) * g.pull L (armTarget e) * matrixOf ar e * H =
      F (armTarget e) * b.family y true e := by
    apply Matrix.mulVec_injective
    funext w
    rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    apply g.graph_coordinate a x b y h _ _ (hp e _ (hh w))
    rw [mulVec_mulVec, g.quotient_commutes hx, ← mulVec_mulVec, mulVec_mulVec _ (g.proj X _),
      eh, ← hN, mulVec_mulVec,mulVec_mulVec,b.incl_move]
  have m : a.project x (armTarget e) * g.restriction X ar e =
      a.family x false e * a.project x (armSource e) := by rw [← hM,a.project_move]
  rw [Matrix.mul_assoc (a.project x _),g.pull_arrow hx,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc _ (g.restriction X ar _),m,Matrix.mul_assoc _ (a.project x _),
    Matrix.mul_assoc, ← Matrix.mul_assoc (a.project x _) (g.extensionBlock X _ _),
    Matrix.mul_assoc _ (g.proj X _),eh] at target
  rw [← source,eq_sub_iff_add_eq,add_comm]
  simpa only [Matrix.mul_assoc] using target

end PacketChart

end ThreePlane.Exchange
