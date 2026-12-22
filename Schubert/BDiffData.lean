module

public import Schubert.BHolDiscBasic
public import Schubert.BHolBasis

@[expose] public section

/-! # Trace coordinates for holomorphic differentials -/

noncomputable section
namespace Schubert.BHol
open Filter Topology
open scoped Classical OnePoint

def Extends (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] g

def Growth (r : ℕ) (g : ℂ → ℂ) : Prop :=
  Extends (fun t => t^r * g (t⁻¹) / t^2)

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

def Trace (f : Fin d → Y → ℂ) (F : Y → ℂ) (B : Fin d → ℂ → ℂ) : Prop :=
  ∀ b a, C.Label b a → ∀ j, B j b = ∑ k, f j (a k) * F (a k)

def Omega (F : Y → ℂ) : Prop :=
  (∀ y, C.p y = ∞ → F y = 0) ∧
  (∀ b ∈ C.D, ∀ y, C.p y = ↑b → F y = 0) ∧
  (∀ b ∉ C.D, ∀ y, C.p y = ↑b → AnalyticAt ℂ (F ∘ C.s y) 0) ∧
  (∀ b ∈ C.D, ∀ y, C.p y = ↑b → Extends (fun t => t^(C.e y-1) * F (C.s y t))) ∧
  ∀ y, C.p y = ∞ → Extends (fun t => F (C.s y t) / t^2)

end Cover
end Schubert.BHol
