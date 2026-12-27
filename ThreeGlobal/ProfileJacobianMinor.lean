module

public import ThreeGlobal.ProfileJacobian
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite Jacobian tests

The full-row-rank test can be performed by enumerating column choices
and checking polynomial determinants for nonvanishing. For polynomials
with integer coefficients this test is independent of the choice of
characteristic-zero field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open MvPolynomial

variable {K R α σ : Type*} [Field K] [CommRing R] [Fintype α]

/-- The rank of a finite polynomial Jacobian over its rational function field. -/
def jacobianRank (p : α → MvPolynomial σ K) : ℕ :=
  (Matrix.of fun i j => algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
    (pderiv j (p i))).rank

/-- The Jacobian test in terms of full row rank. -/
theorem algebraicIndependent_iff_jacobianRank [CharZero K] [Finite σ]
    (p : α → MvPolynomial σ K) :
    AlgebraicIndependent K p ↔ jacobianRank p = Fintype.card α := by
  rw [algebraicIndependent_iff_linearIndependent_jacobian, jacobianRank,
    ← Matrix.finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

variable [DecidableEq α]

/-- Each choice of columns gives a polynomial determinant. Repeated
columns are allowed and contribute zero. -/
def jacobianMinor (p : α → MvPolynomial σ R) (c : α → σ) : MvPolynomial σ R :=
  (Matrix.of fun i j => pderiv (c j) (p i)).det

private theorem fullRank_iff_minor [Finite σ] (M : Matrix α σ K) :
    M.rank = Fintype.card α ↔ ∃ c : α → σ, (M.submatrix id c).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨ι, u, hu, hspan, hli⟩ := exists_linearIndependent' K M.col
    let : Finite ι := Finite.of_injective u hu
    let := Fintype.ofFinite ι
    have hc : Fintype.card ι = Fintype.card α := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
        Matrix.finrank_span_range_col, h]
    let e := Fintype.equivOfCardEq hc.symm
    refine ⟨u ∘ e, ?_⟩
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_col_iff_isUnit]
    exact hli.comp e e.injective
  · rintro ⟨c, hc⟩
    exact le_antisymm M.rank_le_card_height
      ((Matrix.rank_of_det_ne_zero hc).ge.trans (M.rank_submatrix_le id c))

/-- A polynomial-only version of the Jacobian test. -/
theorem algebraicIndependent_iff_jacobianMinor [CharZero K] [Finite σ]
    (p : α → MvPolynomial σ K) :
    AlgebraicIndependent K p ↔ ∃ c : α → σ, jacobianMinor p c ≠ 0 := by
  rw [algebraicIndependent_iff_jacobianRank, jacobianRank, fullRank_iff_minor]
  apply exists_congr
  intro c
  let A := MvPolynomial σ K
  let u := algebraMap A (FractionRing A)
  have inj : Function.Injective u := IsFractionRing.injective A _
  rw [← map_ne_zero_iff u inj, jacobianMinor, RingHom.map_det]
  rfl

/-- The determinant test can be done in any coefficient ring embedding
into the field, in particular in the integers. -/
theorem algebraicIndependent_map_iff_jacobianMinor [CharZero K] [Finite σ]
    (f : R →+* K) (hf : Function.Injective f) (p : α → MvPolynomial σ R) :
    AlgebraicIndependent K (fun i => MvPolynomial.map f (p i)) ↔
      ∃ c : α → σ, jacobianMinor p c ≠ 0 := by
  rw [algebraicIndependent_iff_jacobianMinor]
  apply exists_congr
  intro c
  rw [← map_ne_zero_iff (MvPolynomial.map f) (MvPolynomial.map_injective f hf),
    jacobianMinor, jacobianMinor, RingHom.map_det]
  simp_rw [pderiv_map]
  rfl

end ThreePlane.Profile
