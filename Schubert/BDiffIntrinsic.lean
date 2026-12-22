module

public import Schubert.BDiffHolBasic
public import Schubert.BFormMathlib

@[expose] public section

/-! # The cotangent transformation rule on every overlap

A coefficient in the preferred chart at each point is equivalent to a
holomorphic differential described by functions on the full chart domains
satisfying the ordinary cotangent change-of-coordinate law.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology BGen

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace Y] {H : Y → Submodule ℂ V} (A : ∀ y, Patch E H y)

def Compatible (f : Y → ℂ → ℂ) : Prop :=
  (∀ z, AnalyticOnNhd ℂ (f z) (A z).e.target) ∧
    ∀ y z t, t ∈ (A z).e.target → (A z).e.symm t ∈ (A y).e.source →
      f z t = f y ((A y).e ((A z).e.symm t)) * deriv ((A y).e ∘ (A z).e.symm) t

theorem compatible (c : Hol A) : Compatible A (coeff (fun z => (A z).e) c.val) := by
  refine ⟨?_,coeff_overlap A c.val⟩
  intro z t ht
  let y := (A z).e.symm t
  let φ := (A y).e ∘ (A z).e.symm
  have h : t ∈ ((A z).e.symm.trans (A y).e).source := ⟨ht,(A y).mem⟩
  have a : AnalyticAt ℂ φ t := (A z).transition (A y) t h
  have u : φ t = 0 := (A y).zero
  apply (((c.property y).comp_of_eq a u).fun_mul a.deriv).congr
  filter_upwards [((A z).e.symm.trans (A y).e).open_source.mem_nhds h] with s hs
  exact (coeff_overlap A _ y z s hs.1 hs.2).symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Compatible.realize {f : Y → ℂ → ℂ} (hf : Compatible A f) :
    ∃! c : Hol A, ∀ z, Set.EqOn (coeff (fun x => (A x).e) c.val z) (f z) (A z).e.target := by
  let g : Y → ℂ := fun y => f y 0
  have eq (z : Y) : Set.EqOn (coeff (fun x => (A x).e) g z) (f z) (A z).e.target := by
    intro t ht
    let y := (A z).e.symm t
    have h := hf.2 y z t ht (A y).mem
    rw [show (A y).e ((A z).e.symm t) = 0 from (A y).zero] at h
    exact h.symm
  have h : g ∈ Hol A := fun z =>
    (hf.1 z 0 (zero_mem A z)).congr ((eq z).symm.eventuallyEq_of_mem
      ((A z).e.open_target.mem_nhds (zero_mem A z)))
  refine ⟨⟨g,h⟩,eq,fun c hc => ?_⟩
  apply Subtype.ext
  funext z
  rw [← coeff_zero A c.val z]
  exact hc z (zero_mem A z)

end Schubert.BForm
