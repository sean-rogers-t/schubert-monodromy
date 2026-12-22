module

public import Schubert.BDiffData

@[expose] public section

/-! # The vector space of holomorphic differentials

We store the coefficient relative to the differential of the projection.
At the exceptional fibers the stored value is zero, and holomorphy is
tested after multiplication by the local derivative on punctured charts.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology
open scoped OnePoint

theorem Extends.zero : Extends (fun _ => 0) :=
  ⟨_,analyticAt_const,EventuallyEq.rfl⟩

theorem Extends.add {f g : ℂ → ℂ} (hf : Extends f) (hg : Extends g) :
    Extends (fun t => f t + g t) := by
  obtain ⟨F,a,h⟩ := hf
  obtain ⟨G,b,i⟩ := hg
  exact ⟨_,a.add b,h.add i⟩

theorem Extends.smul {f : ℂ → ℂ} (hf : Extends f) (c : ℂ) :
    Extends (fun t => c * f t) := by
  obtain ⟨F,a,h⟩ := hf
  exact ⟨_,(analyticAt_const (v := c)).fun_mul a,
    h.mono (fun t ht => congrArg (fun v => c * v) ht)⟩

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

def omega : Submodule ℂ (Y → ℂ) where
  carrier := {F | C.Omega F}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => analyticAt_const,?_,?_⟩
    · intro b hb y hy
      simpa only [Pi.zero_apply,mul_zero] using Extends.zero
    intro y hy
    simpa only [Pi.zero_apply,zero_div] using Extends.zero
  add_mem' := by
    rintro F G ⟨z,w,a,u,v⟩ ⟨z',w',a',u',v'⟩
    refine ⟨?_,?_,fun b hb y hy => (a b hb y hy).add (a' b hb y hy),?_,?_⟩
    · intro y hy
      simp only [Pi.add_apply,z y hy,z' y hy,add_zero]
    · intro b hb y hy
      simp only [Pi.add_apply,w b hb y hy,w' b hb y hy,add_zero]
    · intro b hb y hy
      simpa only [Pi.add_apply,mul_add] using (u b hb y hy).add (u' b hb y hy)
    intro y hy
    simpa only [Pi.add_apply,add_div] using (v y hy).add (v' y hy)
  smul_mem' := by
    rintro c F ⟨z,w,a,u,v⟩
    refine ⟨?_,?_,fun b hb y hy => (analyticAt_const (v := c)).fun_smul (a b hb y hy),?_,?_⟩
    · intro y hy
      simp only [Pi.smul_apply,z y hy,smul_zero]
    · intro b hb y hy
      simp only [Pi.smul_apply,w b hb y hy,smul_zero]
    · intro b hb y hy
      simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm c] using (u b hb y hy).smul c
    intro y hy
    simpa only [Pi.smul_apply,smul_eq_mul,mul_div_assoc] using (v y hy).smul c

theorem mem_omega {F : Y → ℂ} : F ∈ C.omega ↔ C.Omega F := Iff.rfl

end Cover
end Schubert.BHol
