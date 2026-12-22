module

public import Schubert.FiberStalkKernel
public import Schubert.EtaleTestDual
public import Schubert.DVRGap

@[expose] public section

/-!
# Descent of order two from a geometric double point to a DVR

Faithful testing gives one inclusion between the extended ideal and
the square of the maximal ideal. For the other, a surjective residue
field map would force any fiber reduced at the original point to be
reduced at the lift. The DVR hypothesis is used only at the final step.
-/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stalk Double DualNumber

universe u
variable {X Y P : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) (f : X ⟶ Y)
    {g : P ⟶ X} {π : P ⟶ Spec ↧K} (H : IsPullback g π f (x ≫ f))
    (q : Spec ↧K ⟶ P) (qx : q ≫ g = x) (qπ : q ≫ π = 𝟙 _)

theorem dual_properties (e : DualNumber K ≃+* ring q) :
    (∀ a b : ring q, res q a = 0 → res q b = 0 → a*b = 0) ∧
    ∃ a, res q a = 0 ∧ a ≠ 0 := by
  constructor
  · have fst (a : ring q) (ha : res q a = 0) : TrivSqZeroExt.fst (e.symm a) = 0 := by
      by_contra ne
      have hu := (Witness.detects_units (Witness.dual K) Witness.dual_nil (e.symm a) ne).map e
      rw [RingEquiv.apply_symm_apply] at hu
      exact (hu.map (res q)).ne_zero ha
    intro a b ha hb
    apply e.symm.injective
    rw [map_mul,map_zero]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,fst a ha,zero_mul,TrivSqZeroExt.fst_zero]
    · rw [DualNumber.snd_mul,fst a ha,fst b hb,zero_mul,mul_zero,add_zero,TrivSqZeroExt.snd_zero]
  · refine ⟨e ε,?_,fun h => ?_⟩
    · apply sq_eq_zero_iff.mp
      rw [← map_pow,← map_pow,eps_pow_two,map_zero,map_zero]
    · have eq : (ε : DualNumber K) = 0 := e.injective (h.trans (map_zero e).symm)
      exact one_ne_zero (congrArg TrivSqZeroExt.snd eq)

theorem residue_representatives
    (hs : Function.Surjective (f.residueFieldMap (atPoint x)).hom) (a : ring x) :
    ∃ b : ring (x ≫ f), a - localMap x f b ∈ maximalIdeal (ring x) := by
  obtain ⟨t,ht⟩ := hs (residue (ring x) a)
  obtain ⟨b,rfl⟩ := residue_surjective (R:=Y.presheaf.stalk (f (atPoint x))) t
  refine ⟨b,?_⟩
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact ht.symm

include H qx qπ in
theorem strict_fiber (hs : Function.Surjective (f.residueFieldMap (atPoint x)).hom)
    (non : ∃ a, res q a = 0 ∧ a ≠ 0) :
    kerFiber x f < maximalIdeal (ring x) := by
  refine lt_of_le_not_ge (quotient_sub x f) ?_
  intro bad
  obtain ⟨r,ker,_,hr⟩ := kernel_to_geometric x f H q qx qπ
  let s := (Spec.preimage (spec q ≫ π)).hom
  have ps : Spec.map (CommRingCat.ofHom s) = spec q ≫ π := Spec.map_preimage _
  have comm : r.comp (localMap x f) = s.comp (res (x ≫ f)) := by
    rw [← comp_iff,← Category.assoc,hr,Category.assoc,H.toCommSq.w,ps,Category.assoc]
  have eq : r = s.comp (res x) := by
    apply RingHom.ext
    intro a
    obtain ⟨b,hb⟩ := residue_representatives x f hs a
    have e₁ : r (a - localMap x f b) = 0 := by
      change _ ∈ RingHom.ker r
      rw [ker]
      exact bad hb
    have e₂ := (res_mem_iff x _).mpr hb
    rw [map_sub,sub_eq_zero] at e₁ e₂
    rw [e₁,RingHom.comp_apply,e₂]
    exact (RingHom.congr_fun comm b).trans
      (congrArg s (RingHom.congr_fun (res_eq x f) b).symm)
  have fac : spec q = Spec.map (CommRingCat.ofHom s) ≫ q := by
    apply H.hom_ext
    · rw [Category.assoc,qx,← hr,eq,CommRingCat.ofHom_comp,Spec.map_comp_assoc]
      exact congrArg (Spec.map (CommRingCat.ofHom s) ≫ ·) (spec_point x)
    · rw [Category.assoc,qπ,Category.comp_id,ps]
  have comp : s.comp (res q) = RingHom.id _ := by
    have h : Spec.map (CommRingCat.ofHom (s.comp (res q))) = 𝟙 _ := by
      rw [← cancel_mono (spec q),CommRingCat.ofHom_comp,Spec.map_comp_assoc,Category.id_comp]
      exact (congrArg (Spec.map (CommRingCat.ofHom s) ≫ ·) (spec_point q)).trans fac.symm
    rw [← Spec.map_id,Spec.map_inj] at h
    exact congrArg CommRingCat.Hom.hom h
  obtain ⟨a,ha,ne⟩ := non
  apply ne
  rw [← RingHom.id_apply (α:=ring q) a,← comp,RingHom.comp_apply,ha,map_zero]

include H qx qπ in
theorem square_le (nil : ∀ a b : ring q, res q a = 0 → res q b = 0 → a*b = 0) :
    maximalIdeal (ring x) ^ 2 ≤ kerFiber x f := by
  obtain ⟨r,ker,red,_⟩ := kernel_to_geometric x f H q qx qπ
  have zero (a) (ha : a ∈ maximalIdeal (ring x)) : res q (r a) = 0 :=
    (RingHom.congr_fun red a).trans ((res_mem_iff x a).mpr ha)
  rw [sq,← ker]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [RingHom.mem_ker,map_mul]
  exact nil _ _ (zero a ha) (zero b hb)

include H qx qπ in
theorem dvr_equality [IsDomain (ring x)] [IsDiscreteValuationRing (ring x)]
    (hs : Function.Surjective (f.residueFieldMap (atPoint x)).hom)
    (e : DualNumber K ≃+* ring q) :
    kerFiber x f = maximalIdeal (ring x) ^ 2 := by
  obtain ⟨nil,non⟩ := dual_properties q e
  exact le_antisymm (dvr_gap (strict_fiber x f H q qx qπ hs non))
    (square_le x f H q qx qπ nil)

end Schubert.FiberStalk
