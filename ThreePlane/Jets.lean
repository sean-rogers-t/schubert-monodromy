module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
First-order tests for a persistent common image line. The tangent hypotheses
concern a moving relation on a branch, beyond pointwise linear algebra.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- One selected flag subspace per active input, the common vector, and
the dependence among its covectors. -/
structure LineData (H : Submodule F V) (P : ι → Submodule F V)
    (e : V) (φ : ι → Dual F V) : Prop where
  nz : e ≠ 0
  inH : e ∈ H
  inP : ∀ i, e ∈ P i
  killsH : ∀ i, ∀ v ∈ H, φ i v = 0
  killsP : ∀ i, ∀ v ∈ P i, φ i v = 0
  nontrivial : ∃ i, φ i ≠ 0
  relation : ∀ x, ∑ i, φ i x = 0

/-- Differentiate membership of e in the moving subspaces, vanishing
of φ on them and the covector sum. -/
structure Jet (P : ι → Submodule F V) (e : V) (φ : ι → Dual F V)
    (Y : ι → End F V) (u : V) (ψ : ι → Dual F V) : Prop where
  member : ∀ i, u - Y i e ∈ P i
  annihilator : ∀ i, ∀ v ∈ P i, ψ i v + φ i (Y i v) = 0
  relation : ∀ x, ∑ i, ψ i x = 0

/-- Every infinitesimal motion tangent to the branch admits a jet. -/
def TargetTangents (P : ι → Submodule F V) (e : V) (φ : ι → Dual F V) : Prop :=
  ∀ Y : ι → End F V, (∑ i, φ i (Y i e)) = 0 → ∃ u ψ, Jet P e φ Y u ψ

/-- Restriction of the equation of a smooth ramification divisor to motions
preserving H. The form may vanish identically there. Along its kernel
the moving line and relation must still be incident to the fixed H. -/
def SourceTangents (H : Submodule F V) (P : ι → Submodule F V)
    (e : V) (φ : ι → Dual F V) : Prop :=
  ∃ ρ : (ι → End F V) →ₗ[F] F, ∀ Y : ι → End F V,
    (∀ i, ∀ v ∈ H, Y i v ∈ H) → ρ Y = 0 →
      ∃ u ψ, Jet P e φ Y u ψ ∧ u ∈ H ∧ ∀ i, ∀ v ∈ H, ψ i v = 0

variable {H : Submodule F V} {P : ι → Submodule F V} {e : V} {φ : ι → Dual F V}

/-- A normalized separating linear functional. -/
lemma separator {U : Submodule F V} {x : V} (h : x ∉ U) :
    ∃ α : Dual F V, α x = 1 ∧ ∀ y ∈ U, α y = 0 := by
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨(f x)⁻¹ • f, ?_, ?_⟩
  · simp [hf]
  intro y hy
  have hz : f y = 0 := hk hy
  simp [hz]

lemma LineData.witness (d : LineData H P e φ) :
    ∃ w : ι → V, (∑ i, φ i (w i)) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := d.nontrivial
  have hh : ∃ x, φ j x ≠ 0 := by
    by_contra! h
    exact hj (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hh
  refine ⟨fun i => if i = j then x else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simpa using hx
  · intro i _ hi
    simp [hi]
  · simp

/-- All simultaneous congruences satisfying the scalar compatibility
equation lift in V. Only the membership equation for a jet is used here. -/
theorem TargetTangents.lift (h : TargetTangents P e φ) (he : e ≠ 0)
    (w : ι → V) (hw : (∑ i, φ i (w i)) = 0) :
    ∃ u, ∀ i, u - w i ∈ P i := by
  obtain ⟨α, hα, _⟩ := separator (U := (⊥ : Submodule F V)) (x := e) (by simpa using he)
  obtain ⟨u, ψ, jet⟩ := h (fun i => α.smulRight (w i)) (by simpa [hα] using hw)
  exact ⟨u, fun i => by simpa [hα] using jet.member i⟩

/-- On the target, a second independent common vector would force a second
independent linear constraint on flag motions. -/
theorem TargetTangents.common (h : TargetTangents P e φ) (d : LineData H P e φ)
    {v : V} (hv : ∀ i, v ∈ P i) : v ∈ Submodule.span F {e} := by
  by_contra hn
  obtain ⟨α, ha, h0⟩ := separator hn
  have he : α e = 0 := h0 _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨w, hw⟩ := d.witness
  obtain ⟨u, ψ, jet⟩ := h (fun i => α.smulRight (w i)) (by simp [he])
  have hz : (∑ i, (ψ i v + φ i (w i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by simpa [ha] using jet.annihilator i v (hv i)
  rw [Finset.sum_add_distrib, jet.relation, zero_add] at hz
  exact hw hz

end ThreePlane
