module

public import Schubert.SpreadDoubleGenerate

@[expose] public section

/-! # A trivial rational fiber algebra forces uniqueness of vertical velocities -/

noncomputable section
namespace Schubert.SpreadDouble
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk Witness DualNumber TrivSqZeroExt

universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

theorem unique_on_fiber (f : X ⟶ Y) (x : Spec ↧K ⟶ X)
    (p q : ring x →+* K[ε])
    (hp : (dual K).toRingHom.comp p = res x) (hq : (dual K).toRingHom.comp q = res x)
    (pq : p.comp (localMap x f) = q.comp (localMap x f)) :
    ∀ b ∈ kerFiber x f, p b = q b := by
  intro b hb
  change b ∈ Submodule.span (ring x) (localMap x f '' (maximalIdeal (ring (x ≫ f)) : Set _)) at hb
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,_,rfl⟩ := hy
    exact RingHom.congr_fun pq t
  | zero => rw [map_zero,map_zero]
  | add y z _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul c y hy h =>
    have z : (q y).fst = 0 := (RingHom.congr_fun hq y).trans (quotient_le x f hy)
    have e : (p c).fst = (q c).fst := RingHom.congr_fun (hp.trans hq.symm) c
    rw [smul_eq_mul,map_mul,map_mul,h]
    apply TrivSqZeroExt.ext
    · rw [fst_mul,fst_mul,e]
    · rw [DualNumber.snd_mul,DualNumber.snd_mul,e,z,mul_zero,mul_zero]

theorem unique_of_trivial (f : X ⟶ Y) (x : Spec ↧K ⟶ X)
    (base : Y ⟶ Spec ↧K) (hx : (x ≫ f) ≫ base = 𝟙 _)
    (triv : maximalIdeal (ring x) ≤ kerFiber x f) : NoVertical f x := by
  let : IsLocalRing K[ε] := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    by_cases h : dual K a = 0
    · exact Or.inr (detects_units (dual K) (dual_nil (K:=K)) _ (by rw [map_sub,map_one,h,sub_zero]; exact one_ne_zero))
    · exact Or.inl (detects_units (dual K) (dual_nil (K:=K)) _ h)
  let : IsLocalHom (dual K).toRingHom := ⟨fun r h => detects_units (dual K) (dual_nil (K:=K)) _ h.ne_zero⟩
  intro v w hv hw eq
  obtain ⟨p,he,hp⟩ := factor_stalk x (dual K).toRingHom v hv
  obtain ⟨q,hf,hq⟩ := factor_stalk x (dual K).toRingHom w hw
  have relation : spec x ≫ f = Spec.map (CommRingCat.ofHom (localMap x f)) ≫ spec (x ≫ f) :=
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  rw [← he,← hf,Category.assoc,Category.assoc,relation,← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc,cancel_mono,Spec.map_inj] at eq
  have same : p.comp (localMap x f) = q.comp (localMap x f) := congrArg CommRingCat.Hom.hom eq
  obtain ⟨s,hs⟩ := split_res (x ≫ f) base hx
  have pe : p = q := by
    apply RingHom.ext
    intro a
    let c := s (res x a)
    have mem : a - localMap x f c ∈ maximalIdeal (ring x) := by
      rw [← res_mem_iff,map_sub,show res x (localMap x f c) = _ from RingHom.congr_fun (res_eq x f) c]
      exact sub_eq_zero.mpr (RingHom.congr_fun hs _).symm
    have e := unique_on_fiber f x p q hp hq same _ (triv mem)
    rw [map_sub,map_sub,show p (localMap x f c) = _ from RingHom.congr_fun same c] at e
    exact sub_left_inj.mp e
  rw [← he,← hf,pe]

end Schubert.SpreadDouble
