module

public import ThreeGlobal.RealizeSquares

/-!
# Independent square classes in a common parameter field

There is no relation supported on a finite collection of different
interval systems unless each participating element is already a square.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial IsFractionRing Finset

variable {K F I ι κ : Type} [Field K] [Field F] [DecidableEq ι] {d : ℕ}

abbrev ParameterRing (K ι κ : Type) [Field K] (d : ℕ) := MvPolynomial (Entry ι κ d) K

def InvariantFraction (κ : Type) [Algebra (ParameterRing K ι κ d) F]
    [IsFractionRing (ParameterRing K ι κ d) F] (A S : ι → Submodule K (Vector K d)) (x : F) :=
  RationalInterval A S (num (ParameterRing K ι κ d) x)
    (den (ParameterRing K ι κ d) x).val

theorem square_of_product_in_field [Fintype I] {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Algebra R F] [IsFractionRing R F] {x : I → F}
    (sq : IsSquare (∏ i, x i)) : IsSquare (∏ i, supportPoly R (x i)) := by
  apply square_of_fraction (F := F)
  rw [map_prod]
  simp_rw [support_eq]
  rw [prod_mul_distrib,prod_pow]
  exact sq.mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)

theorem independent_square_classes [Infinite K] [IsAlgClosed K] [Fintype ι]
    [Fintype κ] [Fintype I] [Algebra (ParameterRing K ι κ d) F]
    [IsFractionRing (ParameterRing K ι κ d) F]
    {A S : I → ι → Submodule K (Vector K d)} {x : I → F}
    (small : Fintype.card κ < d) (apart : ∀ i j, i ≠ j → ∀ k, ¬ A j k ≤ S i k)
    (nz : ∀ i, x i ≠ 0) (inv : ∀ i, InvariantFraction κ (A i) (S i) (x i))
    (sq : IsSquare (∏ i, x i)) (i : I) : IsSquare (x i) := by
  classical
  let R := ParameterRing K ι κ d
  have fixed (j : I) : IntervalInvariant (A j) (S j) (supportPoly R (x j)) :=
    (inv j).product (num_den_reduced _ _)
  have cop (j k : I) (ne : j ≠ k) :=
    interval_separation small (fixed j) (fixed k) (apart j k ne)
      (support_ne (nz j)) (support_ne (nz k))
  exact square_of_support (R := R)
    (square_of_product cop (square_of_product_in_field sq) i)

end ThreePlane.Exchange.Realize
