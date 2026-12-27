module

public import ThreeGlobal.MovingField
public import ThreeCover.Front

/-!
# A line through a tuple of transcendence defect at most one

A transcendental displacement cannot follow a proper locus while a
nonzero linear function vanishing at the origin is algebraic over the
moving coordinates. The missing denominator argument takes place in
the polynomial ring before evaluation at the parameter.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Moving

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L J : Type} [Field K] [Field L] [Algebra K L]

private theorem same_kernel {x z : J → L}
    (height : (MvPolynomial.aeval (R := K) x).ker.height ≤ 1)
    (dep : ¬ AlgebraicIndependent K z)
    (hle : (MvPolynomial.aeval (R := K) z).ker ≤ (MvPolynomial.aeval (R := K) x).ker) :
    (MvPolynomial.aeval (R := K) x).ker = (MvPolynomial.aeval (R := K) z).ker := by
  by_contra hne
  have : (MvPolynomial.aeval (R := K) z).ker.IsPrime := RingHom.ker_isPrime _
  have : (MvPolynomial.aeval (R := K) x).ker.IsPrime := RingHom.ker_isPrime _
  have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle (Ne.symm hne))
  have zero : (MvPolynomial.aeval (R := K) z).ker.height = 0 := by
    have hh := hlt.trans height
    have h : (MvPolynomial.aeval (R := K) z).ker.height + 1 ≤ 0 + 1 := by simpa
    exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ by simp)).mp h)
  exact dep ((RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.height_eq_zero_iff_eq_bot.mp zero))

/-- Even when the moving flags remain on the divisor, the displacement
is transcendental over their coordinate field. -/
theorem line_obstruction (E : IntermediateField K L) {x y z : J → L} {t c : L}
    (hx : ∀ i, x i ∈ E) (hy : ∀ i, y i ∈ E) (hc : c ∈ E) (hne : c ≠ 0)
    (ht : Transcendental E t) (hz : ∀ i, z i = x i + t * y i)
    (height : (MvPolynomial.aeval (R := K) x).ker.height ≤ 1)
    (dep : ¬ AlgebraicIndependent K z) :
    (MvPolynomial.aeval (R := K) x).ker = (MvPolynomial.aeval (R := K) z).ker ∧
      Transcendental (IntermediateField.adjoin K (Set.range z)) (t * c) := by
  let u (i : J) : E[X] := C ⟨x i, hx i⟩ + X * C ⟨y i, hy i⟩
  let φ := MvPolynomial.aeval (R := K) u
  let τ := (aeval (R := E) t).restrictScalars K
  let δ := (aeval (R := E) (0 : L)).restrictScalars K
  have hτ : Function.Injective τ := transcendental_iff_injective.mp ht
  have move : τ.comp φ = MvPolynomial.aeval (R := K) z := by
    ext i
    change aeval t (MvPolynomial.aeval (R := K) u (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [u, map_add, map_mul, aeval_C, aeval_X, hz]
    rfl
  have rest : δ.comp φ = MvPolynomial.aeval (R := K) x := by
    ext i
    change aeval (0 : L) (MvPolynomial.aeval (R := K) u (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [u, map_add, map_mul, aeval_C, aeval_X, zero_mul, add_zero]
    rfl
  have eq := same_kernel height dep (by
    intro p hp
    change MvPolynomial.aeval (R := K) x p = 0
    change MvPolynomial.aeval (R := K) z p = 0 at hp
    rw [← rest, AlgHom.comp_apply]
    rw [← move, AlgHom.comp_apply] at hp
    rw [hτ (hp.trans (map_zero _).symm), map_zero])
  refine ⟨eq, ?_⟩
  intro alg
  let A := Algebra.adjoin K (Set.range z)
  let B := φ.range
  let f : B →ₐ[K] A := (τ.comp B.val).codRestrict A fun b => by
    obtain ⟨p,hp⟩ := b.property
    change τ b.val ∈ Algebra.adjoin K (Set.range z)
    rw [Algebra.adjoin_range_eq_range_aeval, ← move, ← hp]
    exact ⟨p,rfl⟩
  have onto : Function.Surjective f := by
    intro a
    have ha := a.property
    change a.val ∈ Algebra.adjoin K (Set.range z) at ha
    rw [Algebra.adjoin_range_eq_range_aeval, ← move] at ha
    obtain ⟨p,hp⟩ := ha
    exact ⟨φ.rangeRestrict p, Subtype.ext hp⟩
  let v : E[X] := X * C ⟨c,hc⟩
  have alg' : IsAlgebraic A (τ v) := by
    have hv : τ v = t * c := by
      change aeval t (X * C (⟨c,hc⟩ : E)) = _
      rw [map_mul, aeval_X, aeval_C]
      rfl
    rw [hv]
    exact (IsFractionRing.isAlgebraic_iff A (IntermediateField.adjoin K (Set.range z)) L).mpr alg
  have halg : IsAlgebraic B v :=
    IsAlgebraic.of_ringHom_of_comp_eq f τ alg' onto hτ rfl
  have hv : v ≠ 0 := mul_ne_zero X_ne_zero
    (C_ne_zero.mpr (fun h => hne (congrArg Subtype.val h)))
  obtain ⟨b, hb, w, hw⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hv)
  obtain ⟨p, hp⟩ := b.property
  change φ p = b.val at hp
  have h0 : p ∈ (MvPolynomial.aeval (R := K) x).ker := by
    change MvPolynomial.aeval (R := K) x p = 0
    rw [← rest, AlgHom.comp_apply, hp]
    change δ (algebraMap B E[X] b) = 0
    rw [hw, map_mul]
    change aeval (0 : L) (X * C (⟨c,hc⟩ : E)) * _ = 0
    rw [map_mul, aeval_X, zero_mul, zero_mul]
  rw [eq] at h0
  change MvPolynomial.aeval (R := K) z p = 0 at h0
  rw [← move, AlgHom.comp_apply, hp] at h0
  exact hb (Subtype.ext (hτ (h0.trans (map_zero _).symm)))

end ThreePlane.Moving
