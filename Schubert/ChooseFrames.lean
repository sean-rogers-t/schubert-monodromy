module

public import Schubert.GenericFiber

@[expose] public section

/-!
# Choosing frames of the kernels

The total weight indexes the matrix columns by a disjoint union of blocks.
Rank–nullity supplies a basis of each kernel with exactly that block size.
-/

open Module
namespace Schubert.Framed

variable {K α β ι J : Type*} {a : ι → ℕ}

/-- The fiber over i consists of exactly the slots in the i-th block. -/
private noncomputable def fiberSlots (e : J ≃ Σ i, Fin (a i)) (i : ι) :
    Fin (a i) ≃ {j // (e j).1 = i} :=
  Equiv.ofBijective (fun r ↦ ⟨e.symm ⟨i, r⟩, by simp⟩) (by
    constructor
    · intro r t h
      have he : (⟨i, r⟩ : Σ l, Fin (a l)) = ⟨i, t⟩ :=
        e.symm.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj he).2
    · rintro ⟨j, hj⟩
      subst i
      exact ⟨(e j).2, Subtype.ext (e.symm_apply_apply j)⟩)

/-- Surjective equation frames of the prescribed sizes have simultaneous
kernel bases using all matrix columns, with every input represented. -/
theorem exists_frames [Field K] [Fintype α] [Fintype β] [Fintype ι]
    (N : Equations K ι β a) (surj : ∀ i, Function.Surjective (N i))
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ (g : α × β → ι) (b : α × β → β → K), Frames N g b := by
  let e : (α × β) ≃ Σ i, Fin (a i) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, total])
  let g := fun j ↦ (e j).1
  have rank (i : ι) : finrank K (LinearMap.ker (N i)) = a i := by
    have h := (N i).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (surj i), finrank_top, finrank_pi,
      Fintype.card_fin, finrank_pi] at h
    have := sizes i
    omega
  let B (i : ι) : Basis {j // g j = i} K (LinearMap.ker (N i)) :=
    (finBasisOfFinrankEq K _ (rank i)).reindex (fiberSlots e i)
  let b (j : α × β) := (B (g j) ⟨j, rfl⟩).val
  have block (i : ι) : (fun j : {j // g j = i} ↦ b j) =
      (LinearMap.ker (N i)).subtype ∘ (B i) := by
    funext ⟨j, hj⟩
    subst i
    rfl
  refine ⟨g, b, ?_, ?_, ?_⟩
  · intro i
    let j := fiberSlots e i ⟨0, pos i⟩
    exact ⟨j.val, j.property⟩
  · intro i
    rw [block]
    exact (B i).linearIndependent.map' _ (Submodule.ker_subtype _)
  · intro i
    rw [block, Set.range_comp, ← Submodule.map_span, (B i).span_eq, Submodule.map_subtype_top]

end Schubert.Framed
