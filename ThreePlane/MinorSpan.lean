module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Ordinary minors and changes of rows and columns

Vanishing modulo the cube of the parameter is divisibility by `X ^ 3`
in the polynomial ring. Only submatrices selected by injections are
required. Multilinearity extends this to arbitrary vectors and covectors
in the respective spans.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module Polynomial

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

/-- A single matrix entry of the deformation with velocity `A` and
quadratic coefficient `B`, paired against a constant covector. -/
def minorEntry (A B : End F V) (φ : Dual F V) (x : V) : F[X] :=
  C (φ x) + X * C (φ (A x)) + X ^ 2 * C (φ (B x))

/-- The polynomial matrix with the given rows and columns. -/
def minorMatrix (A B : End F V) (φ : I → Dual F V) (x : J → V) : Matrix I J F[X] :=
  Matrix.of fun i j ↦ minorEntry A B (φ i) (x j)

/-- All minors of size `n` vanish modulo the cube of the parameter. -/
def MinorsModCube (n : ℕ) (M : Matrix I J F[X]) : Prop :=
  ∀ (r : Fin n ↪ I) (c : Fin n ↪ J), X ^ 3 ∣ (M.submatrix r c).det

/-- Repetitions do not require additional vanishing hypotheses. -/
theorem MinorsModCube.submatrix {M : Matrix I J F[X]} (hM : MinorsModCube n M)
    (r : Fin n → I) (c : Fin n → J) : X ^ 3 ∣ (M.submatrix r c).det := by
  by_cases hr : Function.Injective r
  · by_cases hc : Function.Injective c
    · exact hM ⟨r, hr⟩ ⟨c, hc⟩
    · obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp hc
      rw [Matrix.det_zero_of_column_eq hne (by intro i; simp [heq])]
      exact dvd_zero _
  · obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp hr
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [heq])]
    exact dvd_zero _

/-- Extend a test on the generators one row at a time. The predicate
is closed under linear combinations in each row separately. -/
private theorem minor_rows_span {W : Type*} [AddCommGroup W] [Module F W]
    (s : I → W) (f : W → Fin n → F[X]) (h0 : f 0 = 0)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (c : F) a, f (c • a) = C c • f a)
    (h : ∀ r : Fin n → I, X ^ 3 ∣ (Matrix.of fun i ↦ f (s (r i))).det)
    (y : Fin n → W) (hy : ∀ i, y i ∈ Submodule.span F (Set.range s)) :
    X ^ 3 ∣ (Matrix.of fun i ↦ f (y i)).det := by
  have aux (t : Finset (Fin n)) : ∀ z : Fin n → W,
      (∀ i, z i ∈ Submodule.span F (Set.range s)) →
      (∀ i ∉ t, z i ∈ Set.range s) → X ^ 3 ∣ (Matrix.of fun i ↦ f (z i)).det := by
    induction t using Finset.induction_on with
    | empty =>
      intro z _ hz
      obtain ⟨r, hr⟩ := Classical.axiomOfChoice (fun i ↦ hz i (Finset.notMem_empty i))
      rw [show z = s ∘ r from funext fun i ↦ (hr i).symm]
      exact h r
    | @insert i t _ ih =>
      intro z hz ht
      let M : Matrix (Fin n) (Fin n) F[X] := Matrix.of fun a ↦ f (z a)
      change X ^ 3 ∣ M.det
      rw [← Matrix.updateRow_eq_self M i]
      refine Submodule.span_induction
        (p := fun w _ ↦ X ^ 3 ∣ (M.updateRow i (f w)).det) ?_ ?_ ?_ ?_ (hz i)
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
      · rw [h0, Matrix.det_eq_zero_of_row_eq_zero i (by simp)]
        exact dvd_zero _
      · intro a b _ _ ha hb
        rw [hadd, Matrix.det_updateRow_add]
        exact dvd_add ha hb
      · intro c a _ ha
        rw [hsmul, Matrix.det_updateRow_smul]
        exact dvd_mul_of_dvd_right ha _
  exact aux Finset.univ y hy (by simp)

/-- Vanishing of the ordinary minors suffices for the same determinant
test with any vectors and covectors in the two spans. -/
theorem MinorsModCube.of_spans {A B : End F V} {φ : I → Dual F V} {x : J → V}
    (hm : MinorsModCube n (minorMatrix A B φ x))
    (ψ : Fin n → Dual F V) (y : Fin n → V)
    (hψ : ∀ i, ψ i ∈ Submodule.span F (Set.range φ))
    (hy : ∀ j, y j ∈ Submodule.span F (Set.range x)) :
    X ^ 3 ∣ (minorMatrix A B ψ y).det := by
  refine minor_rows_span φ (fun f j ↦ minorEntry A B f (y j)) ?_ ?_ ?_ ?_ ψ hψ
  · ext j
    simp [minorEntry]
  · intro a b
    funext j
    simp only [minorEntry, LinearMap.add_apply, map_add, Pi.add_apply]
    ring
  · intro c a
    funext j
    simp only [minorEntry, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  · intro r
    rw [← Matrix.det_transpose]
    refine minor_rows_span x (fun v i ↦ minorEntry A B (φ (r i)) v) ?_ ?_ ?_ ?_ y hy
    · ext i
      simp [minorEntry]
    · intro a b
      funext i
      simp only [minorEntry, map_add, Pi.add_apply]
      ring
    · intro c a
      funext i
      simp only [minorEntry, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · intro c
      have h := hm.submatrix r c
      rw [← Matrix.det_transpose] at h
      exact h

end ThreePlane
