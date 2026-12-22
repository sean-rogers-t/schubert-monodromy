module

public import Schubert.Variation
public import Schubert.Blocks

@[expose] public section

/-!
# Simple vanishing for the marked incidence matrix

The dimension sum is built into the column type α × β. The map g groups
columns into blocks of possibly unequal size. The statement assumes
independence within each block, general linear position of the marks and
nullity one. Both annihilators, the spanning assertion, the column to
perturb and a direction with nonzero slope are consequences.
-/

namespace Schubert
open Matrix Variation

/-- A nonzero relation for a square matrix also gives a nonzero left annihilator. -/
theorem left_annihilator {K J : Type*} [Field K] [Fintype J] [DecidableEq J]
    (M : Matrix J J K) {x : J → K} (hx : x ≠ 0) (hr : M *ᵥ x = 0) :
    ∃ y : J → K, y ≠ 0 ∧ y ᵥ* M = 0 := by
  by_contra h
  have hi : Function.Injective (fun y => y ᵥ* M) := by
    intro u v heq
    change u ᵥ* M = v ᵥ* M at heq
    by_contra hne
    exact h ⟨u - v, sub_ne_zero.mpr hne, by rw [sub_vecMul, heq, sub_self]⟩
  have hi' := mulVec_injective_iff_isUnit.mpr (vecMul_injective_iff_isUnit.mp hi)
  exact hx (hi' (hr.trans (mulVec_zero M).symm))

/-- A single second factor can be varied so that the determinant along
the line is exactly a nonzero scalar times the parameter. -/
theorem simple_det_of_general_marks {K α β ι : Type*} [Field K]
    [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (g : α × β → ι) (v : ι → α → K) (b : α × β → β → K)
    (gp : ∀ s : Finset ι, s.card ≤ Fintype.card α → LinearIndependent K (fun i : s ↦ v i))
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j))
    (hnull : Module.finrank K (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1) :
    ∃ j, ∃ d : β → K, ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      (frameMatrix (v ∘ g) (Function.update b j (b j + t • d))).det = t * c := by
  let M := frameMatrix (v ∘ g) b
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := hnull.symm ▸ Nat.zero_lt_one
  obtain ⟨x, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hx : x.val ≠ 0 := fun he => hne (Subtype.ext he)
  have hr : M *ᵥ x.val = 0 := x.property
  obtain ⟨y, hy, hl⟩ := left_annihilator M hx hr
  have hspan := Blocks.span_eq_top gp hb hx (fun a r => congrFun hr (a,r))
  obtain ⟨j, _, h⟩ :=
    simple_det_of_active_span (v ∘ g) b x.val y hnull hr hy hl hspan
  exact ⟨j, h⟩

end Schubert
