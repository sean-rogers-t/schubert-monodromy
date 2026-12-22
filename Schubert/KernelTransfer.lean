module

public import Schubert.ActiveImage
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Transferring a relation between the two matrix descriptions

Each coefficient in a subspace can be expanded in its chosen frame.
The tensor relation on the coefficients then becomes a right nullvector
of the frame matrix. A one-dimensional kernel makes all such relations
proportional after regrouping.
-/

namespace Schubert.KernelTransfer

open Matrix Module Blocks Variation

variable {K ι α β J : Type*} [Field K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι]

/-- Every relation of the subspace coefficients comes from some vector
in the frame kernel. Spanning of each frame is enough for this lift. -/
theorem exists_relation (v : ι → α → K) (g : α × β → ι) (b : α × β → β → K)
    (U : ι → Submodule K (β → K))
    (frames : ∀ i, U i = Submodule.span K (Set.range fun j : {j // g j = i} ↦ b j))
    (u : ι → β → K) (coeff : ∀ i, u i ∈ U i) (rel : ∀ r, ∑ i, u i r • v i = 0) :
    ∃ x : α × β → K, grouped g b x = u ∧ frameMatrix (v ∘ g) b *ᵥ x = 0 := by
  have expand (i : ι) : ∃ c : {j // g j = i} → K, ∑ j, c j • b j = u i := by
    have h := coeff i
    rw [frames] at h
    exact (Submodule.mem_span_range_iff_exists_fun K).mp h
  choose c hc using expand
  let x := fun j => c (g j) ⟨j, rfl⟩
  have hx : grouped g b x = u := by
    funext i
    rw [grouped, ← hc i]
    refine Finset.sum_congr rfl ?_
    rintro ⟨j, h⟩ _
    subst i
    rfl
  refine ⟨x, hx, ?_⟩
  funext ⟨a, r⟩
  have h := congrFun (rel r) a
  rw [← hx] at h
  simp only [grouped, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.sum_mul] at h
  change ∑ j, (v (g j) a * b j r) * x j = (0 : K)
  rw [← Fintype.sum_fiberwise g (fun j ↦ (v (g j) a * b j r) * x j), ← h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [j.property]
  ac_rfl

/-- A generating frame-kernel vector yields all coefficient relations
up to a scalar. The zero relation is included. -/
theorem unique_relation (v : ι → α → K) (g : α × β → ι) (b : α × β → β → K)
    (U : ι → Submodule K (β → K))
    (frames : ∀ i, U i = Submodule.span K (Set.range fun j : {j // g j = i} ↦ b j))
    (u : ι → β → K) (coeff : ∀ i, u i ∈ U i) (rel : ∀ r, ∑ i, u i r • v i = 0)
    (x : α × β → K) (hx : x ≠ 0) (hright : frameMatrix (v ∘ g) b *ᵥ x = 0)
    (hnull : finrank K (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1) :
    ∃ c : K, c • grouped g b x = u := by
  obtain ⟨z, hz, hrightz⟩ := exists_relation v g b U frames u coeff rel
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one hnull
    (show x ∈ LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin from hright) hx
  have hmem : z ∈ LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin := hrightz
  rw [hline] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_⟩
  rw [← hz, ← hc]
  funext i
  simp only [grouped, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- For a square matrix, a one-dimensional left kernel forces the same
dimension on the right by equality of the two ranks. -/
theorem nullity_one_of_left [Fintype J] (M : Matrix J J K) (y : J → K) (hy : y ≠ 0)
    (hleft : y ᵥ* M = 0) (hline : ∀ z, z ᵥ* M = 0 → ∃ c : K, c • y = z) :
    finrank K (LinearMap.ker M.mulVecLin) = 1 := by
  have he : LinearMap.ker Mᵀ.mulVecLin = Submodule.span K {y} := by
    apply le_antisymm
    · intro z hz
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose] at hz
      exact Submodule.mem_span_singleton.mpr (hline z hz)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, mulVecLin_apply,
        mulVec_transpose, hleft]
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  have ht := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at hm
  rw [finrank_range_mulVecLin, rank_transpose, he, finrank_span_singleton hy] at ht
  exact Nat.add_left_cancel (hm.trans ht.symm)

end Schubert.KernelTransfer
