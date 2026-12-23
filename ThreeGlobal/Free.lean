module

public import ThreeBridge
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Transitivity without a specified divisor

Except when the Grassmannian is a point, the area condition supplies
at least one flag and the ambient dimension is at least two. Setting one
strict coordinate to zero therefore defines a height-one specialization.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open ThreePlane.Frame MvPolynomial

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- Any two geometric generic solution planes are conjugate over the
flag cell field, with no specialization data required. -/
theorem global_transitive (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ σ, geometricAction K n m a σ P = Q := by
  by_cases hk0 : k = 0
  · refine ⟨1, ?_⟩
    rw [map_one]
    exact Subtype.ext ((Submodule.finrank_eq_zero.mp (P.property.1.trans hk0)).trans
      (Submodule.finrank_eq_zero.mp (Q.property.1.trans hk0)).symm)
  by_cases hm0 : m = 0
  · have top (U : ↥(solutions (geometricCell K ι n) a m)) : U.val = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [U.property.1]
      simp [shape.size, hm0]
    refine ⟨1, ?_⟩
    rw [map_one]
    exact Subtype.ext ((top P).trans (top Q).symm)
  have harea : ∑ i, ∑ j, a i j ≠ 0 := shape.area.trans_ne (mul_ne_zero hk0 hm0)
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero harea
  have hn := shape.size
  let t : ↥(strictIndices ι n) := ⟨(i, ⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
  have hp : Prime (X t : CellRing K ι n) := MvPolynomial.prime_X
  let q : Ideal (CellRing K ι n) := Ideal.span {X t}
  have : q.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have ht : q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero) hp.not_isUnit
  let f := IsScalarTower.toAlgHom K (CellRing K ι n) q.ResidueField
  let x := f ∘ X
  have he : (aeval (R := K) x).toRingHom = algebraMap (CellRing K ι n) q.ResidueField :=
    congrArg AlgHom.toRingHom (aeval_unique f).symm
  have hx : (aeval (R := K) x).ker.height = 1 := by
    rw [he, Ideal.ker_algebraMap_residueField, ht]
  exact geometricAction_transitive shape hk positive hx P Q

end ThreePlane.Bridge
