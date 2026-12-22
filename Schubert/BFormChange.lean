module

public import Schubert.BFormChangeLocal
public import Schubert.BFormDegree

@[expose] public section

/-! # Independence of the signed divisor of a meromorphic differential

For any two immersed graph atlases on the same family of planes, the
coefficients of a one-form transform by the centered transition derivatives.
Every order, including a pole order, is preserved pointwise.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology BGen

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace Y] {H : Y → Submodule ℂ V} (A B : ∀ y, Patch E H y)

/-- Reexpress the same pointwise covector in the other centered chart. -/
def rescale (c : Y → ℂ) (z : Y) : ℂ :=
  c z * deriv ((A z).e ∘ (B z).e.symm) 0

theorem change_coeff (c : Y → ℂ) (y : Y) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      coeff (fun z => (B z).e) (rescale A B c) y t =
        coeff (fun z => (A z).e) c y ((A y).e ((B y).e.symm t)) *
          deriv ((A y).e ∘ (B y).e.symm) t := by
  have h0 : 0 ∈ ((B y).e.symm.trans (A y).e).source := by
    refine ⟨zero_mem B y,?_⟩
    change (B y).e.symm 0 ∈ (A y).e.source
    rw [center]
    exact (A y).mem
  filter_upwards [((B y).e.symm.trans (A y).e).open_source.mem_nhds h0] with t ht
  let z := (B y).e.symm t
  have mb : (B y).e.symm t ∈ (B z).e.source := (B z).mem
  have ma : (B y).e.symm t ∈ (A z).e.source := (A z).mem
  have first := transition_deriv (B y) (B z) (A z) ht.1 mb ma
  have second := transition_deriv (B y) (A y) (A z) ht.1 ht.2 ma
  rw [show (B z).e ((B y).e.symm t) = 0 from (B z).zero] at first
  have my : (B y).e.symm t ∈ (A y).e.source := ht.2
  simp only [coeff,rescale,mul_assoc]
  rw [(A y).e.left_inv my]
  exact congrArg (fun v => c z * v) (first.symm.trans second)

/-- Orders computed in one graph atlas are also realized in any other
graph atlas of the same family. -/
theorem change {c : Y → ℂ} {n : Y → ℤ} (h : HasOrder (fun y => (A y).e) c n) :
    ∃ c' : Y → ℂ, HasOrder (fun y => (B y).e) c' n := by
  refine ⟨rescale A B c,?_⟩
  intro y
  obtain ⟨u,au,nu,hu⟩ := h y
  have m : (B y).e.symm 0 ∈ (A y).e.source := by
    rw [center]
    exact (A y).mem
  have a : AnalyticAt ℂ ((A y).e ∘ (B y).e.symm) 0 :=
    (B y).transition (A y) 0 ⟨zero_mem B y,m⟩
  have z : ((A y).e ∘ (B y).e.symm) 0 = 0 := by
    rw [Function.comp_apply,center,(A y).zero]
  exact pullback_order a z (transition_ne (B y) (A y) (zero_mem B y) m)
    (change_coeff A B c y) au nu hu

end Schubert.BForm
