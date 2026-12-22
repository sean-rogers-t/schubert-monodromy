module

public import Schubert.GrassCritical
public import Schubert.IntersectionRank

@[expose] public section

/-! # Every intersection in the geometric fiber is a line -/

namespace Schubert.Intrinsic
open Module Matrix FrameMap FrameInputs ChartInputs Augmented

variable {K α β ι : Type*} [Field K] [Fintype α] {d : ι → ℕ}

/-- Injectivity of the projected tail forces all intersection coefficients
to be multiples of the normalized mark. -/
theorem graph_line (z : Source K α β d) (marks : ∀ i, z.2.1 i ≠ 0)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) (i : ι) :
    finrank K (graph z ⊓ planes (forget z) i : Submodule K _) = 1 := by
  let v := frame (forget z) i (1, -z.1.2 i)
  have ne : v ≠ 0 := mark_nonzero _ (frame_inj z marks inj) i _
  have line : graph z ⊓ planes (forget z) i = Submodule.span K {v} := by
    apply le_antisymm
    · rintro _ ⟨hx, ⟨t, x⟩, rfl⟩
      change frame (forget z) i (t, x) ∈ graph z at hx
      rw [mem_graph, project_frame] at hx
      have coeff : (t, x) = t • ((1 : K), -z.1.2 i) := by
        refine Prod.ext (mul_one t).symm ?_
        change x = t • (-z.1.2 i)
        rw [smul_neg, eq_neg_iff_add_eq_zero]
        exact inj i (hx.trans (mulVec_zero _).symm)
      exact Submodule.mem_span_singleton.mpr ⟨t, by rw [coeff, map_smul]⟩
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = v)
      exact ⟨⟨_, (normalized_mark z i).symm⟩, ⟨_, rfl⟩⟩
  rw [line, finrank_span_singleton ne]

variable {k : Type*} [Field k] [Algebra k K] [Fintype β] [Fintype ι]
  [DecidableEq ι] [DecidableEq β] [DecidableEq α] [CharZero K]
  {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- Every solution over every extension of the generic divisor field has
line intersections, whether or not the solution lies in the graph chart. -/
theorem all_lines (h : Survives k e z) (E : Type*) [Field E] [Algebra K E]
    (H : SolutionsGr E α β)
    (meets : ∀ i, Meets H.toSubmodule
      (inputPoints (mapTarget E (forget z)) (extended_frames h) i).toSubmodule) (i : ι) :
    finrank E (H.toSubmodule ⊓
      (inputPoints (mapTarget E (forget z)) (extended_frames h) i).toSubmodule :
        Submodule E _) = 1 := by
  have ambient : finrank E (Ambient E α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod, finrank_pi, finrank_pi]
  have sol : finrank E H.toSubmodule = Fintype.card α :=
    Nat.add_right_cancel ((GrassField.dimension H).trans ambient)
  change ∀ j, Meets H.toSubmodule (planes (mapTarget E (forget z)) j) at meets
  change finrank E (H.toSubmodule ⊓ planes (mapTarget E (forget z)) i : Submodule E _) = 1
  by_cases reg : Regular H.toSubmodule (planes (mapTarget E (forget z)))
  · have inputs (j : ι) :
        finrank E (planes (mapTarget E (forget z)) j) + a j = Fintype.card β + 1 := by
      rw [planes, LinearMap.finrank_range_of_inj (extended_frames h j), finrank_prod,
        finrank_self, finrank_pi, Fintype.card_fin]
      have := h.sizes j
      omega
    exact regular_lines reg meets ambient sol inputs h.total i
  · rw [unique_plane h _ sol reg, ← map_forget]
    exact graph_line _ (extended_marks h) (extended_inj h) i

end Schubert.Intrinsic
