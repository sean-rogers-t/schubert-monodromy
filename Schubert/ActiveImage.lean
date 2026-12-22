module

public import Schubert.Local
public import Schubert.Stacked

@[expose] public section

/-!
# The image of the selected blocks

Allowing arbitrary second factors gives a surjection once the selected marks
span. Restricting each second factor to its frame span puts the sum in the
image of the original matrix with all unselected columns set to zero.
-/

namespace Schubert.ActiveImage

open Matrix Variation

variable {K α β ι : Type*} [Field K]

/-- A single tensor column, linear in its second factor. -/
def column (v : α → K) : (β → K) →ₗ[K] (α × β → K) where
  toFun d p := v p.1 * d p.2
  map_add' x y := funext fun p ↦ mul_add (v p.1) (x p.2) (y p.2)
  map_smul' c x := funext fun p ↦ mul_left_comm (v p.1) c (x p.2)

/-- Sum the selected tensor columns with unrestricted second factors. -/
noncomputable def sumMap (v : ι → α → K) (s : Finset ι) :
    (s → β → K) →ₗ[K] (α × β → K) :=
  ∑ i : s, (column (v i)).comp (LinearMap.proj i)

theorem sumMap_apply (v : ι → α → K) (s : Finset ι) (w : s → β → K) (a : α) (r : β) :
    sumMap v s w (a, r) = ∑ i : s, v i a * w i r := by
  simp [sumMap, LinearMap.sum_apply, Finset.sum_apply, column]

/-- Solve independently for each coordinate of the second factor. -/
theorem sumMap_surjective (v : ι → α → K) (s : Finset ι)
    (h : LinearMap.range (Stacked.marks v s) = ⊤) :
    Function.Surjective (sumMap (β := β) v s) := by
  intro y
  have hs := LinearMap.range_eq_top.mp h
  choose z hz using fun r : β ↦ hs (fun a ↦ y (a, r))
  refine ⟨fun i r ↦ z r i, ?_⟩
  funext ⟨a, r⟩
  have hr := congrFun (hz r) a
  simp only [Stacked.marks, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hr
  rw [sumMap_apply, ← hr]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [Fintype α] [Fintype β] [DecidableEq ι]

/-- Keep only coefficients belonging to the selected blocks. -/
noncomputable def restricted (v : ι → α → K) (s : Finset ι)
    (g : α × β → ι) (b : α × β → β → K) : (α × β → K) →ₗ[K] (α × β → K) :=
  (frameMatrix (v ∘ g) b).mulVecLin.comp
    ({ toFun := fun x j ↦ if g j ∈ s then x j else 0
       map_add' := by
        intro x y
        funext j
        by_cases h : g j ∈ s <;> simp [h]
       map_smul' := by
        intro c x
        funext j
        by_cases h : g j ∈ s <;> simp [h] } : (α × β → K) →ₗ[K] (α × β → K))

theorem restricted_apply (v : ι → α → K) (s : Finset ι)
    (g : α × β → ι) (b : α × β → β → K) (x : α × β → K) :
    restricted v s g b x =
      frameMatrix (v ∘ g) b *ᵥ (fun j ↦ if g j ∈ s then x j else 0) :=
  rfl

/-- Each selected frame vector contributes its own matrix column.
Linearity then gives every second factor in the span of that frame. -/
theorem mem_range_restricted [DecidableEq α] [DecidableEq β]
    (v : ι → α → K) (s : Finset ι) (g : α × β → ι) (b : α × β → β → K)
    {U : ι → Submodule K (β → K)}
    (frame : ∀ i, U i = Submodule.span K (Set.range fun j : {j // g j = i} ↦ b j))
    (w : s → β → K) (hw : ∀ i : s, w i ∈ U i) :
    sumMap v s w ∈ LinearMap.range (restricted v s g b) := by
  rw [sumMap, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  have h : U i ≤ (LinearMap.range (restricted v s g b)).comap (column (v i)) := by
    rw [frame]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine ⟨Pi.single j.val 1, ?_⟩
    have cut : (fun k ↦ if g k ∈ s then (Pi.single j.val 1 : α × β → K) k else 0) =
        Pi.single j.val 1 := by
      funext k
      by_cases hk : k = j.val
      · subst k
        simp [j.property, i.property]
      · simp [Pi.single_eq_of_ne hk]
    rw [restricted_apply, cut, Matrix.mulVec_single_one]
    funext p
    change v (g j) p.1 * b j p.2 = v i p.1 * b j p.2
    rw [j.property]
  exact h (hw i)

end Schubert.ActiveImage
