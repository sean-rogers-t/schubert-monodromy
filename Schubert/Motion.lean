module

public import Schubert.Framed
public import Schubert.FullSupport
public import Schubert.RowMotion

@[expose] public section

/-!
# The dimension of the active image by differentiation

Fix the marks and vary the equations. Given any tuple w of proposed
coefficient displacements on the active indices, prescribe dN_i u_i =
N_i w_i. This is linear in w. One scalar equation suffices to make the
motion tangent. Then w_i + D u_i is in ker N_i. Since the differentiated
relation has sum zero, the image of w comes from the active columns.
-/

namespace Schubert.Motion
open Module Support Infinitesimal ActiveImage Stacked

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype ι] [DecidableEq ι] {v : ι → α → K} {u : ι → β → K}

/-- Differentiating the relation with the selected marks held fixed. -/
theorem fixed_marks {D : Derivation k K K} {s : Finset ι}
    (rel : ∀ r, ∑ i, u i r • v i = 0)
    (off : ∀ i, i ∉ s → u i = 0)
    (hD : Entries D (marks v s) 0) :
    sumMap v s (fun i => D ∘ u i) = 0 := by
  funext ⟨a,r⟩
  have he : marks v s (fun i => u i r) = 0 := by
    rw [marks, Fintype.linearCombination_apply]
    change ∑ i : s, (fun l : ι => u l r • v l) i = 0
    rw [s.sum_coe_sort (fun l => u l r • v l), ← rel r]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
      rw [off i hi, Pi.zero_apply, zero_smul]
  have h := hD.product_rule (fun i => u i r) a
  rw [he, Pi.zero_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add] at h
  rw [sumMap_apply]
  simp only [marks, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h.symm

/-- The matrix variations used by both the full frame chart and a chart
with chosen pivot entries. The latter needs only compatibility of
row velocities on each kernel, not on the whole ambient space. -/
structure Tests (k : Type*) [Field k] [Algebra k K]
    [Fintype α] [Fintype β] {a : ι → ℕ}
    (v : ι → α → K) (s : Finset ι)
    (N : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)) : Prop where
  joint : Normal.defect (marks v s) + Normal.defect N ≤ 1
  rows : ∃ L : ((β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)) →ₗ[K] K,
    ∀ C, L C = 0 → ∃ D : Derivation k K K, Entries D (marks v s) 0 ∧
    ∀ (i : s) (x : β → K), (∀ j, N x ⟨i,j⟩ = 0) →
      ∀ j, C x ⟨i,j⟩ + N (D ∘ x) ⟨i,j⟩ = 0

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [Fintype ι] in
theorem tests_of_pair {s : Finset ι} {a : ι → ℕ}
    {N : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)}
    (pair : TangentPair k (marks v s) N) : Tests k v s N := by
  refine ⟨pair.defect_le, ?_⟩
  obtain ⟨L,hL⟩ := pair
  refine ⟨L.comp (LinearMap.inr _ _ _), fun C hc => ?_⟩
  obtain ⟨D,hM,hN⟩ := hL (0,C) hc
  refine ⟨D,hM,fun i x hx j => ?_⟩
  exact (hN.product_rule x ⟨i,j⟩).symm.trans (by rw [hx, map_zero])

/-- The quotient by the image of the active columns has dimension at most
one. No upper bound on the dimension of the relation space is assumed. -/
theorem active_codim_le
    {a : ι → ℕ} {U : ι → Submodule K (β → K)} {s : Finset ι}
    {N : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)}
    (pair : Tests k v s N)
    (eqs : ∀ i : s, ∀ x, x ∈ U i ↔ ∀ j : Fin (Fintype.card β - a i), N x ⟨i,j⟩ = 0)
    {g : α × β → ι} {b : α × β → β → K}
    (frame : ∀ i, U i = Submodule.span K (Set.range fun j : {j // g j = i} => b j))
    (rel : ∀ r, ∑ i, u i r • v i = 0) (coeff : ∀ i, u i ∈ U i)
    (onS : ∀ i : s, u i ≠ 0) (off : ∀ i, i ∉ s → u i = 0)
    (spans : LinearMap.range (marks v s) = ⊤) :
    finrank K ((α × β → K) ⧸ LinearMap.range (restricted v s g b)) ≤ 1 := by
  obtain ⟨A,hA⟩ := exists_motion s a N u onS
  obtain ⟨L,hL⟩ := pair.rows
  let R := LinearMap.range (restricted v s g b)
  let φ := L.comp A
  have onto := R.mkQ_surjective.comp (sumMap_surjective (β := β) v s spans)
  apply Normal.one_equation φ (R.mkQ.comp (sumMap v s)) onto
  intro w hw
  obtain ⟨D,hM,hN⟩ := hL (A w) hw
  let du := fun i : s => D ∘ u i
  have hz : sumMap v s du = 0 := fixed_marks rel off hM
  have hu (i : s) : (w + du) i ∈ U i := by
    apply (eqs i _).mpr
    intro j
    have h := hN i (u i) ((eqs i _).mp (coeff i)) j
    rw [hA] at h
    rw [Pi.add_apply, map_add, Pi.add_apply]
    exact h
  have hmem := mem_range_restricted v s g b frame (w + du) hu
  rw [map_add, hz, add_zero] at hmem
  exact (Submodule.Quotient.mk_eq_zero R).mpr hmem

end Schubert.Motion
