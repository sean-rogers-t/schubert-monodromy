module

public import Schubert.TurnGraph
public import Schubert.GenericRegular

@[expose] public section

/-! # A nonsingular moving-frame presentation of any transverse solution

The permutations are fixed once, at the given solution. No genericity
or finiteness assertion is used to justify the differential there.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap FrameInputs Intrinsic Reindex Module Augmented

variable {K α β ι : Type} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem solution_pivot (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (H : Submodule K (Ambient K α β)) (dim : finrank K H = Fintype.card α)
    (lines : ∀ i, finrank K (H ⊓ planes y i : Submodule K _) = 1)
    (reg : Regular H (planes y)) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) (z : SFrame K α β a),
      forget z = rearrange y p q ∧ H.map (Reindex.rows K p).toLinearMap = graph z ∧
      (∀ i, z.2.1 i ≠ 0) ∧ Function.Bijective (differential z) := by
  classical
  have meets (i : ι) : Meets H (planes y i) := by
    obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show (H ⊓ planes y i : Submodule K _) ≠ ⊥ from by
        intro e; have h := lines i; rw [e,finrank_bot] at h; omega)
    exact ⟨x,hx.2,hx.1,ne⟩
  let D : Solutions (Fintype.card α) (planes y) := ⟨H,dim,meets⟩
  obtain ⟨M⟩ := Global.marks_nonempty D
  obtain ⟨p,q,z,h⟩ := presents y ⟨D,M⟩
  have hG : H.map (Reindex.rows K p).toLinearMap = graph z := h.2.1
  have hi : ∀ i, Function.Injective (frame (forget z) i) := by
    rw [h.1]; exact rearrange_inj p y inj q
  have marks := Global.marks_of_frames z hi
  refine ⟨p,q,z,h.1,hG,marks,?_⟩
  have op : OpenTail z.1.1 (forget z) := by
    apply (incident_forget z).openTail hi
    intro i
    rw [LinearMap.graph_eq_range_prod]
    change finrank K (graph z ⊓ planes (forget z) i : Submodule K _) = 1
    rw [← hG,h.1,rearrange_planes,← Submodule.map_inf _ (Reindex.rows K p).injective,
      LinearEquiv.finrank_map_eq]
    exact lines i
  have tails (i : ι) : Function.Injective (z.2.2.2 i).mulVec := by
    obtain ⟨L,hl⟩ := op i
    rw [tail,forget,add_sub_cancel_left] at hl
    exact hl.injective
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have de := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  rw [← regular_rearrange y p q H,hG,← h.1,← GrassField.surjective_iff,
    intrinsic_iff z marks tails] at reg
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank de).mpr reg,reg⟩

end Schubert.Analytic
