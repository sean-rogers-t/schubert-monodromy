module

public import ThreePlane.JointRank
public import ThreePlane.Transverse

/-!
# Exact ranks forced by a transverse square system

Take one independent vector in each kernel row, using only the successive
rank lower bounds. Pairing these vectors with the dual rows gives an
injective family of conormals. Transversality bounds their total dimension
by the dimension of the Grassmannian.
-/

@[expose] public section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k m : ℕ}

/-- One can choose a linearly independent representative of each row.
The successive dimension bounds alone suffice, even without nesting. -/
theorem exists_independent_rows {K : Fin k → Submodule F V}
    (hK : ∀ j, j.val + 1 ≤ finrank F (K j)) :
    ∃ x : Fin k → V, LinearIndependent F x ∧ ∀ j, x j ∈ K j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨x, hx, hmem⟩ := ih (K := fun j ↦ K j.castSucc) (fun j ↦ hK j.castSucc)
    have hn : ¬ K (Fin.last k) ≤ Submodule.span F (Set.range x) := by
      intro h
      have hle := Submodule.finrank_mono h
      rw [finrank_span_eq_card hx, Fintype.card_fin] at hle
      exact (Nat.not_succ_le_self k) ((hK (Fin.last k)).trans hle)
    obtain ⟨v, hv, hvx⟩ := Set.not_subset.mp hn
    refine ⟨Fin.snoc x v, hx.finSnoc hvx, ?_⟩
    intro j
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hv
    | cast i => rw [Fin.snoc_castSucc]; exact hmem i

/-- The dual dimensions give a lower bound for the entire conormal span
when the prescribed kernel ranks are only lower bounds. -/
theorem sum_dualRows_le_finrank_rowSpan {K : Fin k → Submodule F V}
    (hK : ∀ j, j.val + 1 ≤ finrank F (K j)) (D : Fin k → Submodule F (Dual F V)) :
    (∑ j, finrank F (D j)) ≤ finrank F (rowSpan K D) := by
  obtain ⟨x, hx, hmem⟩ := exists_independent_rows hK
  have hin : LinearMap.range (rowSynthesis x D) ≤ rowSpan K D := by
    rintro _ ⟨φ, rfl⟩
    change (∑ j, (φ j).val.smulRight (x j)) ∈ rowSpan K D
    apply Submodule.sum_mem
    intro j _
    exact Submodule.subset_span ⟨j, x j, hmem j, (φ j).val, (φ j).property, rfl⟩
  have h := Submodule.finrank_mono hin
  have : ∀ j, Module.Free F (D j) := fun j ↦ Module.Free.of_divisionRing F (D j)
  rw [LinearMap.finrank_range_of_inj (rowSynthesis_injective hx), finrank_pi_fintype] at h
  exact h

variable [Fintype ι] {H : Submodule F V}

/-- The joint projection is onto, and its kernel contains the stabilizer.
Hence the full conormal codimension is at most the Grassmannian dimension. -/
theorem JointTransverse.sum_rowSpans_le {U : ι → J → Submodule F V}
    (ht : JointTransverse H U) (hn : finrank F V = k + m) (hH : finrank F H = k) :
    (∑ i, finrank F (rowSpan (fun j ↦ H ⊓ U i j)
      (fun j ↦ (H ⊔ U i j).dualAnnihilator))) ≤ k * m := by
  have hj := finrank_joint_add_rowSpans H U
  have hr := projection_rank (joint H U)
  rw [jointTransverse_iff_map_top.mp ht, finrank_top] at hr
  have hs := stabilizer_dim hn hH
  have hv := Submodule.finrank_mono (stabilizer_vertical (H := H) (U := U))
  rw [finrank_prod] at hj
  omega

/-- A transverse solution to a square system attains all its required ranks
and has no nonzero vertical tangent on the Grassmannian. Neither nesting nor
a reference flag basis is required for this direction. -/
theorem JointTransverse.exact_noncritical {U : ι → Fin k → Submodule F V}
    {a : ι → Fin k → ℕ} (ht : JointTransverse H U)
    (hn : finrank F V = k + m) (hH : finrank F H = k)
    (hK : ∀ i j, j.val + 1 ≤ finrank F ↥(H ⊓ U i j))
    (ham : ∀ i j, a i j ≤ m)
    (hU : ∀ i j, finrank F (U i j) ≤ prescribedPivots m (a i) j)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    (∀ i j, finrank F ↥(H ⊓ U i j) = j.val + 1) ∧ ¬ Critical H U := by
  let D := fun i j ↦ (H ⊔ U i j).dualAnnihilator
  let d := fun i j ↦ finrank F (D i j)
  let c := fun i ↦ finrank F (rowSpan (fun j ↦ H ⊓ U i j) (D i))
  have hentry (i : ι) (j : Fin k) :
      a i j + finrank F ↥(H ⊓ U i j) ≤ d i j + (j.val + 1) := by
    have h₀ := Submodule.finrank_sup_add_finrank_inf_eq H (U i j)
    have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (H ⊔ U i j)
    have h₂ := ham i j
    have h₃ := hU i j
    unfold prescribedPivots at h₃
    unfold d D
    omega
  have hle (i : ι) (j : Fin k) : a i j ≤ d i j := by
    have := hentry i j
    have := hK i j
    omega
  have hrow (i : ι) : (∑ j, a i j) ≤ ∑ j, d i j :=
    Finset.sum_le_sum fun j _ ↦ hle i j
  have had : (∑ i, ∑ j, a i j) ≤ ∑ i, ∑ j, d i j :=
    Finset.sum_le_sum fun i _ ↦ hrow i
  have hdc : (∑ i, ∑ j, d i j) ≤ ∑ i, c i :=
    Finset.sum_le_sum fun i _ ↦ sum_dualRows_le_finrank_rowSpan (hK i) (D i)
  have hca : (∑ i, c i) ≤ k * m := ht.sum_rowSpans_le hn hH
  have heq : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, d i j := by omega
  have hsize : (∑ i, c i) = k * m := by omega
  constructor
  · intro i j
    have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hrow i)).mp heq i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle i j)).mp hi j (Finset.mem_univ j)
    have := hentry i j
    have := hK i j
    omega
  · apply (jointTransverse_iff_not_critical _).mp ht
    apply expected_of_size hn hH
    rw [← hsize]
    exact finrank_joint_add_rowSpans H U

end ThreePlane
