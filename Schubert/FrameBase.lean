module

public import Schubert.FrameDerivative

@[expose] public section

/-!
# Extension of the coefficient field for moving frames

The forgetful map and its differential commute with entrywise extension
of scalars. Compatible field derivations give compatible target velocities.
Each target coordinate vector is already defined over the smaller field.
-/

namespace Schubert.FrameMap
open Matrix

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}

section Extension

variable (E : Type*) [Field E] [Algebra K E]

/-- Apply the field map to all marked parameters. -/
def mapSource (z : Source K α β d) : Source E α β d :=
  ((Matrix.of (fun r j ↦ algebraMap K E (z.1.1 r j)), fun i j ↦ algebraMap K E (z.1.2 i j)),
    (fun i r ↦ algebraMap K E (z.2.1 i r)),
    (fun i ↦ Matrix.of fun r j ↦ algebraMap K E (z.2.2.1 i r j)),
    fun i ↦ Matrix.of fun r j ↦ algebraMap K E (z.2.2.2 i r j))

/-- Apply the field map to all input frame entries. -/
def mapTarget (y : Target K α β d) : Target E α β d :=
  ((fun i r ↦ algebraMap K E (y.1 i r)), (fun i r ↦ algebraMap K E (y.2.1 i r)),
    (fun i ↦ Matrix.of fun r j ↦ algebraMap K E (y.2.2.1 i r j)),
    fun i ↦ Matrix.of fun r j ↦ algebraMap K E (y.2.2.2 i r j))

/-- The map of target frames is linear over the smaller field. -/
def targetLinear : Target K α β d →ₗ[K] Target E α β d where
  toFun := mapTarget E
  map_add' y z := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i r
      exact map_add (algebraMap K E) (y.1 i r) (z.1 i r)
    · funext i r
      exact map_add (algebraMap K E) (y.2.1 i r) (z.2.1 i r)
    · funext i
      exact Matrix.ext fun r j ↦ map_add (algebraMap K E) (y.2.2.1 i r j) (z.2.2.1 i r j)
    · funext i
      exact Matrix.ext fun r j ↦ map_add (algebraMap K E) (y.2.2.2 i r j) (z.2.2.2 i r j)
  map_smul' c y := by
    have scalar (a : K) : algebraMap K E (c * a) = c • algebraMap K E a := by
      rw [map_mul, Algebra.smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact funext fun i ↦ funext fun r ↦ scalar (y.1 i r)
    · exact funext fun i ↦ funext fun r ↦ scalar (y.2.1 i r)
    · exact funext fun i ↦ Matrix.ext fun r j ↦ scalar (y.2.2.1 i r j)
    · exact funext fun i ↦ Matrix.ext fun r j ↦ scalar (y.2.2.2 i r j)

@[simp] theorem targetLinear_apply (y : Target K α β d) :
    targetLinear E y = mapTarget E y := rfl

theorem map_forget [Fintype α] (z : Source K α β d) :
    forget (mapSource E z) = mapTarget E (forget z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i r
    simp only [forget, mapSource, mapTarget, w0, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, map_add, map_sum, map_mul]
  · funext i r
    simp only [forget, mapSource, mapTarget, w0, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, map_add, map_sum, map_mul]
  · funext i
    apply Matrix.ext
    intro r j
    simp only [forget, mapSource, mapTarget, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, map_add, map_sum, map_mul]

theorem map_differential [Fintype α] (z dz : Source K α β d) :
    differential (mapSource E z) (mapSource E dz) = mapTarget E (differential z dz) := by
  rw [differential_apply, differential_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i r
    simp only [lin, mapSource, mapTarget, w0, dw0, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, map_add, map_sum, map_mul]
  · funext i r
    simp only [lin, mapSource, mapTarget, dw0, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, map_add, map_sum, map_mul]
  · funext i
    apply Matrix.ext
    intro r j
    simp only [lin, mapSource, mapTarget, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, map_add, map_sum, map_mul]

end Extension

/-- A derivation extending the original one differentiates extended frames
entry by entry in the same way. -/
theorem map_derive {k E : Type*} [Field k] [Field E] [Algebra K E] [Algebra k K] [Algebra k E]
    (D : Derivation k K K) (D' : Derivation k E E)
    (ext : ∀ x : K, D' (algebraMap K E x) = algebraMap K E (D x)) (y : Target K α β d) :
    differentiateTarget D' (mapTarget E y) = mapTarget E (differentiateTarget D y) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i ↦ funext fun r ↦ ext (y.1 i r)
  · exact funext fun i ↦ funext fun r ↦ ext (y.2.1 i r)
  · exact funext fun i ↦ Matrix.ext fun r j ↦ ext (y.2.2.1 i r j)
  · exact funext fun i ↦ Matrix.ext fun r j ↦ ext (y.2.2.2 i r j)

/-- Over the larger field the images of the original frames span the target.
The sum uses one vector for each coordinate, also when the block sizes differ. -/
theorem target_span (E : Type*) [Field E] [Algebra K E] (α β : Type*) {ι : Type*}
    (d : ι → ℕ) [Fintype α] [Fintype β] [Fintype ι] :
    Submodule.span E (Set.range (mapTarget (K := K) (α := α) (β := β) (d := d) E)) = ⊤ := by
  classical
  apply top_unique
  intro y _
  let I := (ι × β) ⊕ (ι × α) ⊕ (Σ i, α × Fin (d i)) ⊕ (Σ i, β × Fin (d i))
  let value : I → E
    | .inl (i, r) => y.1 i r
    | .inr (.inl (i, r)) => y.2.1 i r
    | .inr (.inr (.inl ⟨i, r, j⟩)) => y.2.2.1 i r j
    | .inr (.inr (.inr ⟨i, r, j⟩)) => y.2.2.2 i r j
  let unitVec (l : I) : I → K := Pi.single l 1
  let basisVec (l : I) : Target K α β d :=
    ((fun i r ↦ unitVec l (.inl (i, r))),
      (fun i r ↦ unitVec l (.inr (.inl (i, r)))),
      (fun i ↦ Matrix.of fun r j ↦ unitVec l (.inr (.inr (.inl ⟨i, r, j⟩)))),
      fun i ↦ Matrix.of fun r j ↦ unitVec l (.inr (.inr (.inr ⟨i, r, j⟩))))
  have coord (m : I) : ∑ l : I, value l * algebraMap K E ((Pi.single l (1 : K) : I → K) m) =
      value m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne (Ne.symm hl)]
    · simp
  have expand : (∑ l : I, value l • mapTarget E (basisVec l)) = y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i r
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact coord (.inl (i, r))
    · funext i r
      simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul]
      exact coord (.inr (.inl (i, r)))
    · funext i
      apply Matrix.ext
      intro r j
      simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact coord (.inr (.inr (.inl ⟨i, r, j⟩)))
    · funext i
      apply Matrix.ext
      intro r j
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact coord (.inr (.inr (.inr ⟨i, r, j⟩)))
  rw [← expand]
  apply Submodule.sum_mem
  intro l _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨basisVec l, rfl⟩)

end Schubert.FrameMap
