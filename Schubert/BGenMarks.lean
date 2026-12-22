module

public import Schubert.BGenChart
public import Schubert.BDetRegular

@[expose] public section

/-! # Marked vectors and the velocity of the actual incidence -/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag PenMember OneInput Global Analytic BCut
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {Y : ℂ → Total P} {n : ℕ}

structure Marks (D : GraphData Y n) where
  l : ∀ j, W P j →ₗ[ℂ] ℂ
  m : ℂ → ∀ j, W P j
  am : ∀ j, AnalyticAt ℂ (fun s => m s j) 0
  good : ∀ j, ∀ᶠ s in 𝓝 0, l j (m s j) = 1 ∧ D.Q s (m s j) = 0

namespace GraphData

theorem lift_marks (D : GraphData Y n) (C : Clean P) : Nonempty (Marks D) := by
  have h (j : ι) : ∀ᶠ t in 𝓝 (0:ℂ),
      finrank ℂ (LinearMap.ker (D.Q t).toLinearMap ⊓ W P j : Submodule ℂ (V α β)) = 1 := by
    filter_upwards [D.ran] with t ht
    rw [D.ker,ht]
    exact C.lines (relax P (Y t)) j
  choose l m hm good using fun j =>
    mark_an (W P j) (fun t => (D.Q t).toLinearMap)
      (fun x => ev_an D.aq (analyticAt_const (v:=x))) (h j)
  exact ⟨l,fun s j => m j s,hm,good⟩

/-- The projected graph velocity. -/
def X (D : GraphData Y n) (s : ℂ) : E α →ₗ[ℂ] E β :=
  (D.Q s).toLinearMap.comp (deriv D.G s).toLinearMap

theorem ax (D : GraphData Y n) (x : E α) : AnalyticAt ℂ (fun s => D.X s x) 0 := by
  have := FiniteDimensional.completeSpace ℂ (E α →L[ℂ] V α β)
  exact ev_an D.aq (ev_an D.ag.deriv (analyticAt_const (v:=x)))

end GraphData

variable {D : GraphData Y n}
namespace Marks
variable (M : Marks D)

def v (s : ℂ) (j : ι) : E α := D.L (M.m s j)

theorem av (j : ι) : AnalyticAt ℂ (fun s => M.v s j) 0 :=
  ((D.L.comp (W P j).subtypeL).analyticAt _).comp (M.am j)

theorem gv (j : ι) : ∀ᶠ s in 𝓝 0, D.G s (M.v s j) = M.m s j := by
  filter_upwards [M.good j] with s h
  have mem : (M.m s j : V α β) ∈ LinearMap.ker (D.Q s).toLinearMap := h.2
  rw [D.ker] at mem
  obtain ⟨x,e⟩ := mem
  change D.G s x = M.m s j at e
  rw [v,← e,D.left]

theorem mm (j : ι) : ∀ᶠ s in 𝓝 0, (M.m s j : V α β) ∈ plane (Y s) := by
  filter_upwards [M.gv j,D.ran] with s h hr
  rw [← hr]
  exact ⟨M.v s j,h⟩

theorem mem (j : ι) : (M.m 0 j : V α β) ∈ plane (Y 0) := (M.mm j).self_of_nhds

theorem ne (j : ι) : (M.m 0 j : V α β) ≠ 0 := by
  intro h
  have e : M.m 0 j = 0 := Subtype.ext h
  have := (M.good j).self_of_nhds.1
  rw [e,map_zero] at this
  exact zero_ne_one this

def c (s : ℂ) (j : ι) : W P j := deriv (fun t => M.m t j) s

theorem ac (j : ι) : AnalyticAt ℂ (fun s => M.c s j) 0 := by
  have := FiniteDimensional.completeSpace ℂ (W P j)
  exact (M.am j).deriv

theorem along (j : ι) : ∀ᶠ s in 𝓝 0,
    (M.c s j : V α β) = deriv D.G s (M.v s j) + D.G s (deriv (fun t => M.v t j) s) ∧
      M.l j (M.c s j) = 0 := by
  have := FiniteDimensional.completeSpace ℂ (W P j)
  have := FiniteDimensional.completeSpace ℂ (E α →L[ℂ] V α β)
  filter_upwards [(M.am j).eventually_analyticAt,(M.av j).eventually_analyticAt,
    D.ag.eventually_analyticAt,(M.gv j).eventually_nhds,(M.good j).eventually_nhds]
    with s ha hb hg h1 h2
  have d : HasDerivAt (fun t => M.m t j) (M.c s j) s := ha.differentiableAt.hasDerivAt
  constructor
  · have dv := hg.differentiableAt.hasDerivAt.clm_apply hb.differentiableAt.hasDerivAt
    have dw := (W P j).subtypeL.hasFDerivAt.comp_hasDerivAt s d
    exact dw.unique (dv.congr_of_eventuallyEq (h1.mono fun _ e => e.symm))
  · have dl := (M.l j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s d
    exact dl.unique ((hasDerivAt_const s (1:ℂ)).congr_of_eventuallyEq (h2.mono fun _ e => e.1))

theorem motion (j : ι) : ∀ᶠ s in 𝓝 0,
    D.X s (M.v s j) = D.Q s (M.c s j) ∧ M.l j (M.c s j) = 0 := by
  filter_upwards [M.along j] with s h
  refine ⟨?_,h.2⟩
  rw [h.1,map_add,D.qg,add_zero]
  rfl

def tangent (s : ℂ) : BDet.D (E α) (E β) (W P) := (D.X s,M.c s)

theorem tangent_eq [Fintype ι] (ψ : W P i →ₗ[ℂ] W P i →ₗ[ℂ] ℂ) :
    ∀ᶠ s in 𝓝 0, BDet.T (W P) i (M.v s) (M.m s) (D.Q s).toLinearMap M.l ψ (M.tangent s) =
      (0,0,ψ (M.m s i) (M.c s i)) := by
  filter_upwards [eventually_all.mpr M.motion] with s h
  exact Prod.ext (funext fun j => sub_eq_zero.mpr (h j).1)
    (Prod.ext (funext fun j => (h j).2) rfl)

/-- A nonzero tangent of the normalized marked curve must move H. -/
theorem moving (C : Clean P) (ht : M.tangent 0 ≠ 0) : ∃ x, D.Q 0 (deriv D.G 0 x) ≠ 0 := by
  by_contra! bad
  apply ht
  refine Prod.ext (LinearMap.ext bad) (funext fun j => ?_)
  have hy : (M.c 0 j : V α β) ∈ plane (Y 0) := by
    rw [← D.kernel]
    exact ((M.motion j).self_of_nhds.1.symm.trans (bad _))
  obtain ⟨r,hr⟩ := normal_eq (S:=plane (Y 0) ⊓ W P j)
    ⟨M.mem j,(M.m 0 j).property⟩ (M.ne j) (C.lines (relax P (Y 0)) j) (M.c 0 j) ⟨hy,(M.c 0 j).property⟩
  have e : r • M.m 0 j = M.c 0 j := Subtype.ext hr
  have h := (M.motion j).self_of_nhds.2
  rw [← e,map_smul,(M.good j).self_of_nhds.1,smul_eq_mul,mul_one] at h
  change M.c 0 j = 0
  rw [← e,h,zero_smul]

end Marks
end Schubert.BGen
