module

public import Schubert.PenFlagInterval
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # A fixed alternating form for all adapted bases

An adapted basis has two leading coordinates followed by a tail.
Any two forms cutting out that tail in the upper space induce a
nonzero scalar multiple of the coordinate wedge in every such basis.
-/

noncomputable section
namespace Schubert.BDet
open LinearMap PenFlag

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def wedge (a b : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  b.smulRight a - a.smulRight b

theorem wedge_apply (a b : V →ₗ[ℂ] ℂ) (x y : V) :
    wedge a b x y = b x * a y - a x * b y := rfl

theorem wedge_self (a b : V →ₗ[ℂ] ℂ) (x : V) : wedge a b x x = 0 := by
  rw [wedge_apply, mul_comm, sub_self]

variable (L : (ℂ × ℂ × U) →ₗ[ℂ] V) (inj : Function.Injective L)

include inj in
theorem leading_forms :
    ∃ p q : V →ₗ[ℂ] ℂ, (∀ x y z, p (L (x,y,z)) = x ∧ q (L (x,y,z)) = y) ∧
      ∀ w ∈ range L, w ∈ range (tail L) ↔ p w = 0 ∧ q w = 0 := by
  obtain ⟨R,hR⟩ := L.exists_leftInverse_of_injective (ker_eq_bot.mpr inj)
  let p := (fst ℂ ℂ (ℂ × U)).comp R
  let q := (fst ℂ ℂ U).comp ((snd ℂ ℂ (ℂ × U)).comp R)
  have eq (x y : ℂ) (z : U) : p (L (x,y,z)) = x ∧ q (L (x,y,z)) = y := by
    have h : R (L (x,y,z)) = (x,y,z) := DFunLike.congr_fun hR _
    simp [p,q,h]
  refine ⟨p,q,eq,fun w hw => ⟨?_,?_⟩⟩
  · rintro ⟨z,rfl⟩
    exact eq 0 0 z
  · obtain ⟨⟨x,y,z⟩,rfl⟩ := hw
    rw [(eq x y z).1, (eq x y z).2]
    rintro ⟨rfl,rfl⟩
    exact ⟨z,rfl⟩

variable (a b : V →ₗ[ℂ] ℂ)
    (ker : ∀ w ∈ range L, w ∈ range (tail L) ↔ a w = 0 ∧ b w = 0)

include ker in
private theorem expand (x y : ℂ) (z : U) :
    a (L (x,y,z)) = x * a (L (1,0,0)) + y * a (L (0,1,0)) ∧
    b (L (x,y,z)) = x * b (L (1,0,0)) + y * b (L (0,1,0)) := by
  have hz := (ker (L (0,0,z)) (mem_range_self L _)).mp ⟨z,rfl⟩
  have h : L (x,y,z) = x • L (1,0,0) + y • L (0,1,0) + L (0,0,z) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    simp [Prod.smul_mk]
  simp only [h, map_add, map_smul, smul_eq_mul, hz.1, hz.2, add_zero, and_self]

include inj ker in
private theorem independent :
    b (L (0,1,0)) * a (L (1,0,0)) - a (L (0,1,0)) * b (L (1,0,0)) ≠ 0 := by
  intro h
  let X := L (0,1,0)
  let Y := L (1,0,0)
  have force (x y : ℂ) (ha : x * a Y + y * a X = 0) (hb : x * b Y + y * b X = 0) :
      x = 0 ∧ y = 0 := by
    have he := expand L a b ker x y 0
    obtain ⟨z,hz⟩ := (ker _ (mem_range_self L (x,y,0))).mpr ⟨he.1.trans ha,he.2.trans hb⟩
    have eq : (x,y,(0 : U)) = (0,0,z) := inj hz.symm
    exact ⟨congrArg Prod.fst eq, congrArg (fun u => u.2.1) eq⟩
  have ha := force (a X) (-a Y) (by ring) (by
    change b X * a Y - a X * b Y = 0 at h
    rw [neg_mul, ← sub_eq_add_neg, mul_comm (a Y), ← neg_sub, h, neg_zero])
  have hb := force (b X) (-b Y) (by
    rw [neg_mul, ← sub_eq_add_neg, mul_comm (b Y)]
    exact h) (by ring)
  have bad := (force 0 1 (by rw [zero_mul, one_mul, ha.1, zero_add])
    (by rw [zero_mul, one_mul, hb.1, zero_add])).2
  exact one_ne_zero bad

include inj ker in
theorem wedge_in_frame :
    ∃ (c : ℂ) (p q : V →ₗ[ℂ] ℂ), c ≠ 0 ∧
      (∀ x y z, p (L (x,y,z)) = x ∧ q (L (x,y,z)) = y) ∧
      (∀ w ∈ range L, w ∈ range (tail L) ↔ p w = 0 ∧ q w = 0) ∧
      ∀ x ∈ range L, ∀ y ∈ range L, wedge a b x y = c * (q x * p y - p x * q y) := by
  obtain ⟨p,q,hpq,hker⟩ := leading_forms L inj
  refine ⟨_,p,q,independent L inj a b ker,hpq,hker,?_⟩
  rintro _ ⟨⟨x,y,z⟩,rfl⟩ _ ⟨⟨u,v,w⟩,rfl⟩
  rw [wedge_apply, (expand L a b ker x y z).1, (expand L a b ker x y z).2,
    (expand L a b ker u v w).1, (expand L a b ker u v w).2,
    (hpq x y z).1, (hpq x y z).2, (hpq u v w).1, (hpq u v w).2]
  ring

end Schubert.BDet
