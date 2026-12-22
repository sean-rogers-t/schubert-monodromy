module

public import Schubert.Residual
public import Schubert.Family

@[expose] public section

/-!
# Numerical obstructions to a proper active span

The lower bound comes from the actual incidence problem. The upper bound
comes from a common vector and an explicit expected intersection bound
on the frame spaces. Establishing that bound at the relevant generic
point is a separate geometric step.
-/
open Module
namespace Schubert.Bounds

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V] [Fintype ι] [DecidableEq ι] {k m : ℕ}

/-- If a finite fiber has a partial solution P of rank k − 1, the
remaining conditions have total weight at least m. -/
theorem residual_lower [Infinite 𝕜] (P : Submodule 𝕜 V) (K : ι → Submodule 𝕜 V)
    (a : ι → ℕ) (s : Finset ι)
    (ambient : finrank 𝕜 V = k + m)
    (dims : ∀ i, finrank 𝕜 (K i) + a i = m + 1)
    (hyper : finrank 𝕜 P + 1 = k) (hits : ∀ i ∈ s, Meets P (K i))
    (finite : Finite (Solutions k K)) : m ≤ ∑ i ∈ sᶜ, a i := by
  by_contra! h
  obtain ⟨T,hPT,hd,hT⟩ := Residual.exists_large P K a sᶜ (by
    intro i _ _
    have := dims i
    omega)
  obtain ⟨f⟩ := Family.injection K hPT (by omega) (by
    intro i
    by_cases hi : i ∈ s
    · exact Or.inl (hits i hi)
    exact hT i (Finset.mem_compl.mpr hi))
  rw [hyper] at f
  let _ := Finite.of_injective f f.injective
  exact not_finite 𝕜

/-- Expected codimension of the joint intersection is the sum of the
individual codimensions, truncated at the dimension of the ambient space. -/
def Expected {β : Type*} (U : ι → Submodule 𝕜 (β → 𝕜)) (a : ι → ℕ)
    (s : Finset ι) (m : ℕ) : Prop :=
  finrank 𝕜 (⨅ i ∈ s, U i : Submodule 𝕜 (β → 𝕜)) ≤ m - ∑ i ∈ s, (m - a i)

/-- At k active indices a common nonzero direction gives the opposite
strict inequality under the expected intersection bound. -/
theorem common_upper {β : Type*} [Fintype β]
    (U : ι → Submodule 𝕜 (β → 𝕜)) (a : ι → ℕ) (s : Finset ι)
    (sizes : ∀ i, a i ≤ m) (total : ∑ i, a i = k * m)
    (count : s.card = k) (expected : Expected U a s m)
    {w : β → 𝕜} (hw : w ≠ 0) (common : ∀ i ∈ s, w ∈ U i) :
    ∑ i ∈ sᶜ, a i < m := by
  let C := (⨅ i ∈ s, U i : Submodule 𝕜 (β → 𝕜))
  have hin : w ∈ C := (Submodule.mem_iInf _).mpr fun i =>
    (Submodule.mem_iInf _).mpr fun hi => common i hi
  have pos : 0 < finrank 𝕜 C :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w,hin⟩, fun h => hw (congrArg Subtype.val h)⟩
  have hlt : 0 < m - ∑ i ∈ s, (m - a i) := lt_of_lt_of_le pos expected
  have hsum : (∑ i ∈ s, (m - a i)) + ∑ i ∈ s, a i = k * m := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ s, m := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (sizes i)
      _ = _ := by simp [count]
  have htotal := (Finset.sum_add_sum_compl s a).trans total
  omega

end Schubert.Bounds
