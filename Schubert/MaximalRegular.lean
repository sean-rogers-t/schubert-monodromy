module

public import Schubert.MaximalFrame
public import Schubert.IntrinsicVelocity

@[expose] public section

/-!
# Intrinsic regularity survives the quotient in both directions

First realize the independent prescribed velocities on the whole kernel.
Subtract this motion from the remaining inputs, then project their
velocities to the quotient and lift a compatible solution there.
Conversely, a solution velocity fixing the prescribed points induces
a velocity on the quotient. No intersection dimension assumption is used.
-/

noncomputable section
namespace Schubert.Maximal
open Module GrassGraph Intrinsic

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {M : ι → Prop}
  (e : V ≃ₗ[K] W × ({i // M i} → K))
  (P : ι → Submodule K V)

theorem left_on {U : Submodule K V} (d : Disjoint U (LinearMap.ker (proj e))) :
    ∃ s : W →ₗ[K] V, ∀ x ∈ U, s (proj e x) = x := by
  have zero : LinearMap.ker ((proj e).comp U.subtype) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (Submodule.disjoint_def.mp d _ x.property hx)
  obtain ⟨r,hr⟩ := ((proj e).comp U.subtype).exists_leftInverse_of_injective zero
  exact ⟨U.subtype.comp r, fun x hx =>
    congrArg U.subtype (DFunLike.congr_fun hr ⟨x,hx⟩)⟩

variable [Fintype ι] [DecidablePred M]

theorem prescribed_motion (h : Prescribed e P) (Y : ι → V →ₗ[K] V) :
    ∃ S : V →ₗ[K] V, ∀ j : {i // M i}, ∀ x ∈ P j.val, S x = Y j.val x := by
  classical
  let S : V →ₗ[K] V := ∑ j : {i // M i},
    ((LinearMap.proj j).comp (vert e)).smulRight (Y j.val (axis e j))
  have Saxis (j : {i // M i}) : S (axis e j) = Y j.val (axis e j) := by
    simp [S,LinearMap.sum_apply,LinearMap.smulRight_apply,vert_apply,axis,Pi.single_apply]
  refine ⟨S,fun j x hx => ?_⟩
  rw [h j] at hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul,map_smul,Saxis]

theorem regular_up {H : Submodule K V} (h : Prescribed e P) (d : Avoids e P)
    (c : LinearMap.ker (proj e) ≤ H)
    (reg : Regular (H.map (proj e)) (reduced e P)) : Regular H P := by
  rw [regular_iff_ambient] at reg ⊢
  intro Y
  obtain ⟨S,hS⟩ := prescribed_motion e P h Y
  choose s hs using fun j : {i // ¬ M i} => left_on e (d j)
  let Z := fun j : {i // ¬ M i} => (proj e).comp ((Y j.val - S).comp (s j))
  obtain ⟨A,hA⟩ := reg Z
  refine ⟨S + (incl e 0).comp (A.comp (proj e)),fun i x hx px => ?_⟩
  by_cases hi : M i
  · have fixed : S x = Y i x := hS ⟨i,hi⟩ x px
    have ker : proj e x = 0 := by
      change x ∈ P (⟨i,hi⟩ : {i // M i}).val at px
      rw [h ⟨i,hi⟩] at px
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp px
      rw [map_smul,proj_axis,smul_zero]
    simp [ker,fixed]
  · let j : {i // ¬ M i} := ⟨i,hi⟩
    have mem := hA j (proj e x) ⟨x,hx,rfl⟩ ⟨x,px,rfl⟩
    change _ ∈ (H.map (proj e) ⊔ (P i).map (proj e) : Submodule K W) at mem
    rw [← Submodule.map_sup] at mem
    have cc : LinearMap.ker (proj e) ≤ H ⊔ P i := c.trans le_sup_left
    rw [← Submodule.comap_map_eq_self cc, Submodule.mem_comap, LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,← sub_sub,map_sub,proj_incl]
    simpa only [Z,LinearMap.comp_apply,hs j x px,LinearMap.sub_apply] using mem

theorem regular_down {H : Submodule K V} (h : Prescribed e P)
    (c : LinearMap.ker (proj e) ≤ H) (reg : Regular H P) :
    Regular (H.map (proj e)) (reduced e P) := by
  rw [regular_iff_ambient] at reg ⊢
  intro Z
  let Y := fun i => if hi : M i then 0 else
    (incl e 0).comp ((Z ⟨i,hi⟩).comp (proj e))
  obtain ⟨A,hA⟩ := reg Y
  have preserves : LinearMap.ker (proj e) ≤ H.comap A := by
    rw [ker_le_iff]
    intro j
    have cj : axis e j ∈ H := (ker_le_iff e H).mp c j
    have pj : P j.val ≤ H := by rw [h j,Submodule.span_singleton_le_iff_mem]; exact cj
    have mem := hA j.val (axis e j) cj (by rw [h j];exact Submodule.mem_span_singleton_self _)
    rw [sup_eq_left.mpr pj,show Y j.val = 0 from dite_eq_left j.property,
      LinearMap.zero_apply,zero_sub,Submodule.neg_mem_iff] at mem
    exact mem
  refine ⟨(proj e).comp (A.comp (incl e 0)),fun j w hw pw => ?_⟩
  obtain ⟨x,px,rfl⟩ := Submodule.mem_map.mp pw
  have hx : x ∈ H := by
    rw [← Submodule.comap_map_eq_self c]
    exact hw
  have mem := hA j.val x hx px
  have diff : A (x - incl e 0 (proj e x)) ∈ H :=
    preserves (LinearMap.mem_ker.mpr (by rw [map_sub,proj_incl,sub_self]))
  have together := (H ⊔ P j.val : Submodule K V).add_mem mem
    (show A (x - incl e 0 (proj e x)) ∈ (H ⊔ P j.val : Submodule K V) from
      Submodule.mem_sup_left diff)
  rw [map_sub,sub_add_sub_cancel,show Y j.val = _ from dite_eq_right j.property,
    LinearMap.comp_apply,LinearMap.comp_apply] at together
  change _ ∈ H.map (proj e) ⊔ (P j.val).map (proj e)
  rw [← Submodule.map_sup]
  exact Submodule.mem_map.mpr ⟨_,together,by rw [map_sub,proj_incl];rfl⟩

theorem regular_iff {H : Submodule K V} (h : Prescribed e P) (d : Avoids e P)
    (c : LinearMap.ker (proj e) ≤ H) :
    Regular H P ↔ Regular (H.map (proj e)) (reduced e P) :=
  ⟨regular_down e P h c,regular_up e P h d c⟩

end Schubert.Maximal
