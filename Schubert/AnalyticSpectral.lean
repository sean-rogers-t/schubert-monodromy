module

public import Schubert.AnalyticProblem
public import Schubert.RelativeProblem
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# From continuous families to scheme points

Each point of a topological space T gives an evaluation map on its
complex-valued continuous functions. The resulting map to the spectrum
is continuous. Thus a Grassmannian family over that ring gives a
continuous family of points of the relative parameter scheme.
-/

noncomputable section
namespace Schubert.Analytic
open AlgebraicGeometry CategoryTheory Global

variable {T : Type} [TopologicalSpace T]

abbrev evalAt (t : T) := ContinuousMap.evalAlgHom ℂ ℂ t

def evalPrime (t : T) : PrimeSpectrum C(T,ℂ) :=
  PrimeSpectrum.comap (evalAt t).toRingHom (IsLocalRing.closedPoint ℂ)

theorem mem_evalPrime (t : T) (f : C(T,ℂ)) : f ∈ (evalPrime t).asIdeal ↔ f t = 0 := by
  change f t ∈ IsLocalRing.maximalIdeal ℂ ↔ f t = 0
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

theorem continuous_evalPrime : Continuous (evalPrime (T:=T)) := by
  rw [continuous_iff_isClosed]
  intro Z h
  obtain ⟨S,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp h
  have he : evalPrime ⁻¹' PrimeSpectrum.zeroLocus S = ⋂ f : S, {t : T | f.val t = 0} := by
    ext t
    rw [Set.mem_preimage,PrimeSpectrum.mem_zeroLocus,Set.mem_iInter]
    exact ⟨fun h f => (mem_evalPrime t f.val).mp (h f.property),
      fun h f hf => (mem_evalPrime t f).mpr (h ⟨f,hf⟩)⟩
  rw [he]
  exact isClosed_iInter (fun f => isClosed_eq f.val.continuous continuous_const)

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def inputPoint (B : Space α β a) : Relative.Base ℂ α β a :=
  (Relative.input ℂ (a:=a) B) (IsLocalRing.closedPoint ℂ)

theorem continuous_family (B : Inputs C(T,ℂ) α β (Model.inputRanks α β a)) :
    Continuous (fun t => inputPoint (a:=a) (mapInputs (evalAt t).toRingHom B)) := by
  have he : (fun t => inputPoint (a:=a) (mapInputs (evalAt t).toRingHom B)) =
      (Relative.input ℂ (a:=a) B) ∘ evalPrime := by
    funext t
    rw [inputPoint,← Relative.input_natural]
    rfl
  rw [he]
  exact (Relative.input ℂ (a:=a) B).continuous.comp continuous_evalPrime

end Schubert.Analytic
