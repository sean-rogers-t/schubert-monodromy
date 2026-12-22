module

public import Schubert.Conormal

@[expose] public section

/-!
# Contraction of the incidence relation

The tensor sum `∑ i, v i ⊗ u i` acts on a vector `y` by
`∑ i, (u i y) • v i`. A zero sum contracts to zero against any velocity
`X` of the solution. The tangent equations then transfer this vanishing
to the input velocities.
-/

namespace Schubert.Pairing

variable {K H Q ι : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup Q] [Module K Q] [Fintype ι]
  {v : ι → H} {u : ι → Q →ₗ[K] K}

/-- A zero tensor relation annihilates every velocity of the solution.
Only the coordinates of the finitely many `X (v i)` enter the contraction. -/
theorem contract_relation (rel : ∀ y : Q, ∑ i, (u i y) • v i = 0) (X : H →ₗ[K] Q) :
    ∑ i, u i (X (v i)) = 0 := by
  classical
  let B := Module.Free.chooseBasis K Q
  let s := Finset.univ.biUnion fun i => (B.repr (X (v i))).support
  have expand (i : ι) : ∑ j ∈ s, B.coord j (X (v i)) • B j = X (v i) := by
    have hi : (B.repr (X (v i))).support ⊆ s :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
    have he := B.linearCombination_repr (X (v i))
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hi (fun j a => a • B j)
        (fun j _ => zero_smul K (B j))] at he
    exact he
  calc
    _ = ∑ i, ∑ j ∈ s, u i (B j) * B.coord j (X (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = u i (∑ j ∈ s, B.coord j (X (v i)) • B j) := congrArg (u i) (expand i).symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = ∑ j ∈ s, ∑ i, u i (B j) * B.coord j (X (v i)) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hz := congrArg ((B.coord j).comp X) (rel (B j))
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, LinearMap.comp_apply] using hz

/-- Conversely, testing the contraction on rank-one velocities already
recovers the tensor relation. -/
theorem relation_iff :
    (∀ y : Q, ∑ i, (u i y) • v i = 0) ↔
      ∀ X : H →ₗ[K] Q, ∑ i, u i (X (v i)) = 0 := by
  refine ⟨contract_relation, ?_⟩
  intro test y
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hne
  have hz := test (φ.smulRight y)
  simp only [LinearMap.smulRight_apply, map_smul, smul_eq_mul] at hz
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm] at hφ
  exact zero_ne_one (hz.symm.trans hφ)

/-- Here `w i` is a representative in the quotient `Q` of the velocity
of the i-th input evaluated on its mark. A tangent lift `X` forces the
conormal pairing of all these velocities to vanish. -/
theorem annihilates_tangent (rel : ∀ y : Q, ∑ i, (u i y) • v i = 0)
    (X : H →ₗ[K] Q) (w : ι → Q) (tangent : ∀ i, u i (X (v i) - w i) = 0) :
    ∑ i, u i (w i) = 0 := by
  have he (i : ι) : u i (X (v i)) = u i (w i) :=
    sub_eq_zero.mp ((map_sub (u i) _ _).symm.trans (tangent i))
  exact (Finset.sum_congr rfl (fun i _ => (he i).symm)).trans (contract_relation rel X)

end Schubert.Pairing
