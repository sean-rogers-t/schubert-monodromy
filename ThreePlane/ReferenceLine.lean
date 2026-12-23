module

public import ThreePlane.Critical

/-!
# A dimension alternative at a noncritical reference plane

Each linearized incidence constraint is covered by a chosen kernel space
or by a chosen space of covectors. If neither family spans the required
space, a rank-one operator gives a nonzero fixed-input tangent.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {H : Submodule F V} {U : ι → J → Submodule F V}
  {K : ι → Submodule F V} {D : ι → Submodule F (Dual F V)}

/-- If both sums miss a required direction, choose a form killing every
`K i` and a vector killed by every `D i`. Their product is critical. -/
theorem reference_line_witness
    (cover : ∀ i j, H ⊓ U i j ≤ K i ∨ (H ⊔ U i j).dualAnnihilator ≤ D i)
    (hK : ¬ H ≤ iSup K) (hD : ¬ H.dualAnnihilator ≤ iSup D) :
    ∃ (φ : Dual F V) (v : V), CriticalAt H U (φ.smulRight v) := by
  obtain ⟨x, hx, hxK⟩ := Set.not_subset.mp hK
  obtain ⟨φ, hφx, hφ⟩ := separator hxK
  have hn : ¬ (iSup D).dualCoannihilator ≤ H := by
    intro h
    apply hD
    simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using
      Submodule.dualAnnihilator_anti h
  obtain ⟨v, hv, hvH⟩ := Set.not_subset.mp hn
  refine ⟨φ, v, ?_, ?_⟩
  · intro i j y hy
    change (φ.smulRight v - 0) y ∈ H ⊔ U i j
    rw [sub_zero, LinearMap.smulRight_apply]
    rcases cover i j with hk | hd
    · rw [hφ y (le_iSup K i (hk hy)), zero_smul]
      exact Submodule.zero_mem _
    · apply (H ⊔ U i j).smul_mem
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
      intro ψ hψ
      exact (Submodule.mem_dualCoannihilator v).mp hv ψ (le_iSup D i (hd hψ))
  · intro h
    apply hvH
    change v ∈ H
    simpa only [LinearMap.smulRight_apply, hφx, one_smul] using action_eq_zero.mp h x hx

/-- The spanning alternative does not require finitely many inputs. -/
theorem reference_line_spans (h0 : ¬ Critical H U)
    (cover : ∀ i j, H ⊓ U i j ≤ K i ∨ (H ⊔ U i j).dualAnnihilator ≤ D i) :
    H ≤ iSup K ∨ H.dualAnnihilator ≤ iSup D := by
  by_cases hK : H ≤ iSup K
  · exact Or.inl hK
  right
  by_contra hD
  obtain ⟨φ, v, hc⟩ := reference_line_witness cover hK hD
  exact h0 ⟨φ.smulRight v, hc⟩

variable [Fintype ι]

private theorem finrank_iSup_bound (W : ι → Submodule F V) :
    finrank F ↥(iSup W) ≤ ∑ i, finrank F (W i) := by
  classical
  have aux (s : Finset ι) : finrank F ↥(s.sup W) ≤ ∑ i ∈ s, finrank F (W i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (W i) (s.sup W)
      omega
  rw [← Finset.sup_univ_eq_iSup]
  exact aux _

/-- The numerical alternative for finite input families. It holds even if
the selected spaces extend beyond `H` or its annihilator. -/
theorem reference_line_bound (h0 : ¬ Critical H U)
    (cover : ∀ i j, H ⊓ U i j ≤ K i ∨ (H ⊔ U i j).dualAnnihilator ≤ D i) :
    finrank F H ≤ ∑ i, finrank F (K i) ∨
      finrank F H.dualAnnihilator ≤ ∑ i, finrank F (D i) := by
  rcases reference_line_spans h0 cover with h | h
  · exact Or.inl ((Submodule.finrank_mono h).trans (finrank_iSup_bound K))
  · exact Or.inr ((Submodule.finrank_mono h).trans (finrank_iSup_bound D))

end ThreePlane
