module

public import Schubert.FrameMap
public import Schubert.Height

@[expose] public section

/-!
# Field derivations of moving frames

Applying a field derivation to the input frame coordinates gives the same
velocity as differentiating the marked parameters first and then applying
the differential of the forgetful map.
-/

namespace Schubert.FrameMap
open Matrix

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] {d : ι → ℕ}

/-- Apply the derivation to each entry of a rectangular matrix. -/
def differentiateMatrix (D : Derivation k K K) (A : Matrix α β K) : Matrix α β K :=
  Matrix.of fun r j ↦ D (A r j)

/-- Differentiate the graph, line, mark and frame parameters. -/
def differentiate (D : Derivation k K K) (z : Source K α β d) : Source K α β d :=
  ((differentiateMatrix D z.1.1, fun i j ↦ D (z.1.2 i j)),
    (fun i r ↦ D (z.2.1 i r)),
    (fun i ↦ differentiateMatrix D (z.2.2.1 i)),
    fun i ↦ differentiateMatrix D (z.2.2.2 i))

/-- Differentiate all four blocks of the input frames. -/
def differentiateTarget (D : Derivation k K K) (y : Target K α β d) : Target K α β d :=
  ((fun i r ↦ D (y.1 i r)), (fun i r ↦ D (y.2.1 i r)),
    (fun i ↦ differentiateMatrix D (y.2.2.1 i)),
    fun i ↦ differentiateMatrix D (y.2.2.2 i))

/-- All scalars occurring in the four target blocks. -/
def targetEntries (y : Target K α β d) : Set K :=
  {t | ∃ i r, y.1 i r = t} ∪ {t | ∃ i r, y.2.1 i r = t} ∪
  {t | ∃ i r j, y.2.2.1 i r j = t} ∪ {t | ∃ i r j, y.2.2.2 i r j = t}

theorem zero_entries (D : Derivation k K K) (y : Target K α β d)
    (h : differentiateTarget D y = 0) : ∀ t ∈ targetEntries y, D t = 0 := by
  rintro t (((⟨i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨i, r, j, rfl⟩) | ⟨i, r, j, rfl⟩)
  · exact congrArg (fun z : Target K α β d ↦ z.1 i r) h
  · exact congrArg (fun z : Target K α β d ↦ z.2.1 i r) h
  · exact congrArg (fun z : Target K α β d ↦ z.2.2.1 i r j) h
  · exact congrArg (fun z : Target K α β d ↦ z.2.2.2 i r j) h

private theorem deriv_mulVec [Fintype β] (D : Derivation k K K)
    (A : Matrix α β K) (x : β → K) (r : α) :
    D ((A *ᵥ x) r) =
      (differentiateMatrix D A *ᵥ x) r + (A *ᵥ (fun j ↦ D (x j))) r := by
  simp only [Matrix.mulVec, dotProduct, differentiateMatrix, Matrix.of_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (x j), add_comm]

private theorem deriv_mul {γ : Type*} [Fintype β] (D : Derivation k K K)
    (A : Matrix α β K) (B : Matrix β γ K) (r : α) (j : γ) :
    D ((A * B) r j) =
      (differentiateMatrix D A * B) r j + (A * differentiateMatrix D B) r j :=
  deriv_mulVec D A (fun i ↦ B i j) r

private theorem deriv_w0 (D : Derivation k K K) (z : Source K α β d) (i : ι) (r : α) :
    D (w0 z i r) = dw0 z (differentiate D z) i r := by
  rw [w0, Pi.add_apply, map_add, deriv_mulVec, ← add_assoc]
  rfl

/-- The product rule for the forgetful map in moving frames. -/
theorem differentiate_forget [Fintype α] (D : Derivation k K K) (z : Source K α β d) :
    differential z (differentiate D z) = differentiateTarget D (forget z) := by
  rw [differential_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i r
    change _ = D ((z.1.1 *ᵥ w0 z i) r + (z.2.2.2 i *ᵥ z.1.2 i) r)
    rw [map_add, deriv_mulVec, deriv_mulVec, funext (deriv_w0 D z i)]
    exact add_assoc _ _ _
  · funext i r
    exact (deriv_w0 D z i r).symm
  · funext i
    apply Matrix.ext
    intro r j
    change _ = D ((z.1.1 * z.2.2.1 i) r j + z.2.2.2 i r j)
    rw [map_add, deriv_mul]
    rfl

end Schubert.FrameMap
