module

public import Schubert.BValDegree
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Analytic sections over the marked fiber at infinity -/

noncomputable section
namespace Schubert.BHol
open Filter Topology Set
open scoped Classical OnePoint

structure Cover (Y : Type) [TopologicalSpace Y] (d : ℕ) where
  p : Y → OnePoint ℂ
  s : Y → ℂ → Y
  e : Y → ℕ
  D : Set ℂ
  inf : Fin d ≃ ↥(p ⁻¹' {∞})
  positive : 0 < d
  cont : Continuous p
  param : ∀ y, BVal.Param (s y) y
  degree : ∀ y, e y = 1 ∨ e y = 2
  finite : ∀ y (b : ℂ), p y = ↑b → ∀ᶠ t in 𝓝 (0:ℂ), p (s y t) = ↑(b + t ^ e y)
  infinite : ∀ y, p y = ∞ → ∀ᶠ t in 𝓝[≠] (0:ℂ), p (s y t) = ↑(t⁻¹)
  simple_inf : ∀ y, p y = ∞ → e y = 1
  finite_D : D.Finite
  fin : ∀ b, (p ⁻¹' {b}).Finite
  size : ∀ b : ℂ, Nat.card (p ⁻¹' {↑b}) + (if b ∈ D then 1 else 0) = d
  bad : ∀ b : ℂ, b ∈ D ↔ ∃ y, p y = ↑b ∧ e y = 2
  unique : ∀ y z, p y = p z → e y = 2 → e z = 2 → y = z

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- The values stored over infinity are the leading coefficients for degree n. -/
def sec (n : ℕ) : Submodule ℂ (Y → ℂ) where
  carrier := {f | (∀ y, C.p y ≠ ∞ → AnalyticAt ℂ (f ∘ C.s y) 0) ∧
    ∀ y, C.p y = ∞ → AnalyticAt ℂ (fun t => if t = 0 then f y else t^n * f (C.s y t)) 0}
  zero_mem' := by
    constructor
    · intro y _; exact analyticAt_const
    intro y _
    simp only [Pi.zero_apply,mul_zero,ite_self]
    exact analyticAt_const
  add_mem' := by
    rintro f g ⟨h,h'⟩ ⟨k,k'⟩
    refine ⟨fun y hy => (h y hy).fun_add (k y hy),fun y hy => ?_⟩
    apply ((h' y hy).fun_add (k' y hy)).congr
    filter_upwards with t
    simp only [Pi.add_apply,mul_add]
    split <;> rfl
  smul_mem' := by
    rintro c f ⟨h,h'⟩
    refine ⟨fun y hy => (analyticAt_const (v:=c)).fun_smul (h y hy),fun y hy => ?_⟩
    apply ((analyticAt_const (v:=c)).fun_smul (h' y hy)).congr
    filter_upwards with t
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> ring

def lead : (Y → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun f i := f (C.inf i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Ample : Prop := ∃ n : ℕ, ∀ v : Fin d → ℂ, ∃ f ∈ C.sec n, C.lead f = v

def JetIndependent (f : Fin d → Y → ℂ) : Prop :=
  ∀ (b : ℂ) (v : Fin d → ℂ),
    (∀ y, C.p y = ↑b → ∑ j, v j * f j y = 0) →
    (∀ y, C.p y = ↑b → C.e y = 2 → ∑ j, v j * deriv (f j ∘ C.s y) 0 = 0) →
    ∀ j, v j = 0

end Cover
end Schubert.BHol
