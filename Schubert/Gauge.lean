module

public import Schubert.Framed

@[expose] public section

/-!
# First-order variations in normalized coordinates

Subtracting a multiple of each marked column fixes its pivot. For the
equation rows, subtracting combinations of the rows in the same block
fixes the identity submatrix. Both operations preserve the normal map.
-/

noncomputable section
namespace Schubert.Gauge

open Stacked Framed Normal

variable {K α β ι : Type*} [Field K]

section Marks

variable [DecidableEq ι]

/-- Diagonal matrix recording the variations of the mark pivots. -/
def markDiag (p : ι → α) (s : Finset ι) :
    ((s → K) →ₗ[K] (α → K)) →ₗ[K] ((s → K) →ₗ[K] (s → K)) where
  toFun A := LinearMap.pi fun i : s ↦ A (Pi.single i 1) (p i) • LinearMap.proj i
  map_add' A B := by
    apply LinearMap.ext
    intro x
    funext i
    simp [add_mul]
  map_smul' c A := by
    apply LinearMap.ext
    intro x
    funext i
    simp [mul_assoc]

variable (v : ι → α → K) (p : ι → α) (s : Finset ι)

/-- Remove the infinitesimal rescaling of each marked column. -/
def markFix :
    ((s → K) →ₗ[K] (α → K)) →ₗ[K] ((s → K) →ₗ[K] (α → K)) :=
  LinearMap.id - (LinearMap.compRight K (marks v s)).comp (markDiag p s)

theorem markFix_single (A : (s → K) →ₗ[K] (α → K)) (i : s) :
    markFix v p s A (Pi.single i 1) =
      A (Pi.single i 1) - A (Pi.single i 1) (p i) • v i := by
  have h : markDiag p s A (Pi.single i 1) =
      A (Pi.single i 1) (p i) • (Pi.single i 1 : s → K) := by
    funext l
    by_cases he : l = i
    · subst l
      simp [markDiag]
    · simp [markDiag, Pi.single_eq_of_ne he]
  change A (Pi.single i 1) - marks v s (markDiag p s A (Pi.single i 1)) = _
  rw [h, map_smul, marks_single]

theorem markFix_pivot (hv : ∀ i, v i (p i) = 1)
    (A : (s → K) →ₗ[K] (α → K)) (i : s) :
    markFix v p s A (Pi.single i 1) (p i) = 0 := by
  rw [markFix_single, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv, mul_one, sub_self]

theorem markFix_normal (A : (s → K) →ₗ[K] (α → K)) :
    normalMap (marks v s) (markFix v p s A) = normalMap (marks v s) A := by
  change normalMap (marks v s) (A - (marks v s).comp (markDiag p s A)) = _
  rw [map_sub, sub_eq_self, normalMap_apply_eq_zero_iff]
  exact fun x _ ↦ ⟨markDiag p s A x, rfl⟩

end Marks

section Rows

variable [Fintype β] [DecidableEq β] {a : ι → ℕ}
  (N : Equations K ι β a) (q : ∀ i, Fin (Fintype.card β - a i) → β) (s : Finset ι)

/-- Insert the equation values at the chosen pivot positions of a single block. -/
def pivotSection (i : ι) : (Fin (Fintype.card β - a i) → K) →ₗ[K] (β → K) :=
  Fintype.linearCombination K (fun j ↦ Pi.single (q i j) 1)

/-- In block i replace the variation Cᵢ by Cᵢ − Cᵢ Qᵢ Nᵢ, where Qᵢ inserts
values at the pivot positions. This is a linear operation on variations. -/
def rowFix :
    ((β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)) →ₗ[K]
      ((β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)) where
  toFun C := LinearMap.pi fun z : Rows s a (Fintype.card β) ↦
    (LinearMap.proj z).comp (C.comp (LinearMap.id - (pivotSection q z.1).comp (N z.1)))
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro x; rfl

theorem rowFix_pivot
    (hn : ∀ i j l, N i (Pi.single (q i j) 1) l = if l = j then 1 else 0)
    (C : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K))
    (i : s) (j l : Fin (Fintype.card β - a i)) :
    rowFix N q s C (Pi.single (q i j) 1) ⟨i, l⟩ = 0 := by
  have h : N i (Pi.single (q i j) 1) = Pi.single j 1 := by
    funext t
    rw [hn, Pi.single_apply]
  have hq : pivotSection q i (Pi.single j (1 : K)) = Pi.single (q i j) 1 := by
    simp [pivotSection, Fintype.linearCombination_apply, Pi.single_apply]
  change C (Pi.single (q i j) 1 - pivotSection q i (N i (Pi.single (q i j) 1))) ⟨i, l⟩ = 0
  rw [h, hq, sub_self, map_zero]
  rfl

theorem rowFix_kernel (C : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K))
    (i : s) (x : β → K) (hx : N i x = 0) (j : Fin (Fintype.card β - a i)) :
    rowFix N q s C x ⟨i, j⟩ = C x ⟨i, j⟩ := by
  change C (x - pivotSection q i (N i x)) ⟨i, j⟩ = _
  rw [hx, map_zero, sub_zero]

theorem rowFix_normal (C : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)) :
    normalMap (stack N s) (rowFix N q s C) = normalMap (stack N s) C := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply congrArg (LinearMap.range (stack N s)).mkQ
  funext ⟨i, j⟩
  exact rowFix_kernel N q s C i x
    (funext fun l ↦ congrFun (LinearMap.mem_ker.mp hx) ⟨i, l⟩) j

end Rows

end Schubert.Gauge
