module

public import ThreePlane.Affine
public import ThreePlane.MinorLift

/-!
# Ordinary coordinate minors over an arbitrary coefficient algebra

Determinants are multilinear over the target ring. In particular, the
usual coordinate minors suffice for tests on arbitrary constant covectors
and vectors. The argument uses no division in the target ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {I J : Type*} {A : Type*} [CommRing A] {n : ℕ}

/-- The ordinary minors of a fixed size, selecting distinct rows and columns. -/
def VanishingMinors (n : ℕ) (M : Matrix I J A) : Prop :=
  ∀ (a : Fin n ↪ I) (b : Fin n ↪ J), (M.submatrix a b).det = 0

theorem VanishingMinors.submatrix {M : Matrix I J A} (hm : VanishingMinors n M)
    (a : Fin n → I) (b : Fin n → J) : (M.submatrix a b).det = 0 := by
  by_cases ha : Function.Injective a
  · by_cases hb : Function.Injective b
    · exact hm ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hb
    exact Matrix.det_zero_of_column_eq hn (by intro k; simp [he])
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp ha
  exact Matrix.det_zero_of_row_eq hn (by ext k; simp [he])

section Bilinear

variable {R W Z : Type*} [CommRing R] [Algebra R A]
    [AddCommGroup W] [Module R W] [AddCommGroup Z] [Module R Z]

/-- Allow an arbitrary linear combination in one more row, keeping the
entries in the other rows fixed. -/
private theorem det_rows_span (s : I → W) (f : W →ₗ[R] (Fin n → A))
    (h : ∀ a : Fin n → I, (Matrix.of fun i ↦ f (s (a i))).det = 0)
    (y : Fin n → W) (hy : ∀ i, y i ∈ Submodule.span R (Set.range s)) :
    (Matrix.of fun i ↦ f (y i)).det = 0 := by
  have aux (t : Finset (Fin n)) : ∀ z : Fin n → W,
      (∀ i, z i ∈ Submodule.span R (Set.range s)) →
      (∀ i ∉ t, z i ∈ Set.range s) → (Matrix.of fun i ↦ f (z i)).det = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      intro z _ hz
      obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i ↦ hz i (Finset.notMem_empty i))
      rw [show z = s ∘ a from funext fun i ↦ (ha i).symm]
      exact h a
    | @insert i t _ ih =>
      intro z hz ht
      let M : Matrix (Fin n) (Fin n) A := Matrix.of fun j ↦ f (z j)
      change M.det = 0
      rw [← Matrix.updateRow_eq_self M i]
      refine Submodule.span_induction
        (p := fun w _ ↦ (M.updateRow i (f w)).det = 0) ?_ ?_ ?_ ?_ (hz i)
      · rintro _ ⟨a, rfl⟩
        have hm : M.updateRow i (f (s a)) =
            Matrix.of fun j ↦ f (Function.update z i (s a) j) := by
          ext j l
          by_cases hj : j = i <;> simp [hj, M, Matrix.updateRow_apply]
        rw [hm]
        refine ih (Function.update z i (s a)) ?_ ?_
        · intro j
          by_cases hj : j = i
          · subst j
            rw [Function.update_self]
            exact Submodule.subset_span ⟨a, rfl⟩
          · rw [Function.update_of_ne hj]
            exact hz j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact ⟨a, rfl⟩
          · rw [Function.update_of_ne hji]
            exact ht j (by simp [hji, hj])
      · rw [map_zero, Matrix.det_eq_zero_of_row_eq_zero i (by simp)]
      · intro a b _ _ ha hb
        rw [map_add, Matrix.det_updateRow_add, ha, hb, add_zero]
      · intro c a _ ha
        have he : f (c • a) = algebraMap R A c • f a := by
          funext j
          rw [map_smul, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
        rw [he, Matrix.det_updateRow_smul, ha, mul_zero]
  exact aux Finset.univ y hy (by simp)

/-- The generator test implies vanishing on the two spans for any bilinear
array over a commutative algebra. In particular one can take `R = A`. -/
theorem VanishingMinors.of_spans {M : W →ₗ[R] Z →ₗ[R] A} {s : I → W} {t : J → Z}
    (hm : VanishingMinors n (Matrix.of fun i j ↦ M (s i) (t j)))
    (y : Fin n → W) (z : Fin n → Z)
    (hy : ∀ i, y i ∈ Submodule.span R (Set.range s))
    (hz : ∀ j, z j ∈ Submodule.span R (Set.range t)) :
    (Matrix.of fun i j ↦ M (y i) (z j)).det = 0 := by
  refine det_rows_span s (LinearMap.pi fun j ↦ M.flip (z j)) ?_ y hy
  intro a
  rw [← Matrix.det_transpose]
  refine det_rows_span t (LinearMap.pi fun i ↦ M (s (a i))) ?_ z hz
  intro b
  have h := hm.submatrix a b
  rw [← Matrix.det_transpose] at h
  exact h

end Bilinear

variable {L V τ : Type*} [Field L] [Algebra L A] [AddCommGroup V] [Module L V]
    {H P : Submodule L V}

/-- Project each column to the quotient and take its coordinates there. -/
def projectedArray (d : Basis I L (V ⧸ P)) (c : Basis J L H)
    (M : Dual L V →ₗ[L] H →ₗ[L] A) : Matrix I J A :=
  Matrix.of fun i j ↦ M ((d.coord i).comp P.mkQ) (c j)

/-- An arbitrary basis of the quotient and of the source suffices to test
the rank constraint at a single step. -/
theorem projectedArray_minors_iff [Finite I] (d : Basis I L (V ⧸ P)) (c : Basis J L H)
    (M : Dual L V →ₗ[L] H →ₗ[L] A) :
    VanishingMinors n (projectedArray d c M) ↔
      ∀ φ : Fin n → Dual L V, (∀ i, φ i ∈ P.dualAnnihilator) →
        ∀ x : Fin n → H, (Matrix.of fun i j ↦ M (φ i) (x j)).det = 0 := by
  constructor
  · intro hm φ hφ x
    unfold projectedArray at hm
    refine hm.of_spans φ x ?_ ?_
    · rw [span_quotientJet_rows d]
      exact hφ
    · rw [c.span_eq]
      exact fun _ ↦ Submodule.mem_top
  · intro h a b
    apply h (fun i ↦ (d.coord (a i)).comp P.mkQ) _ (fun j ↦ c (b j))
    intro i
    rw [← span_quotientJet_rows d]
    exact Submodule.subset_span ⟨a i, rfl⟩

/-- Replace all determinantal relations by the ordinary minors of one
projected array in arbitrary coordinates at each step. -/
theorem relations_iff_basis {S : τ → Type*} [∀ i, Finite (S i)] (p : End L V)
    (U : τ → Submodule L V) (r : τ → ℕ) (d : ∀ i, Basis (S i) L (V ⧸ U i))
    (c : Basis J L H) (M : Dual L V →ₗ[L] H →ₗ[L] A) :
    Relations p U r M ↔
      (∀ (φ : Dual L V) (x : H), M (φ.comp p) x = algebraMap L A (φ x)) ∧
      ∀ i, VanishingMinors (r i + 1) (projectedArray (d i) c M) := by
  unfold Relations
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ (projectedArray_minors_iff _ _ _).symm

end ThreePlane.Affine
