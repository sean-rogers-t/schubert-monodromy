module

public import ThreeGlobal.Infinity
public import ThreeGlobal.DvrStability
public import ThreeGlobal.ScaleDeriv
public import ThreeGlobal.ScaleSeparation
public import ThreeGlobal.ScaleMinpoly

/-!
# The estimate at infinity and the inertia fixed field

Use the full integral closure of the scaled polynomial chart localized at
(T), inside E(T). No finiteness of E/F or unramifiedness at infinity is
assumed. Algebraic closedness of K enters only after the estimate.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place

open MvPolynomial Scale

variable (K ι F E : Type) [Field K] [Field E] [CharZero K]
    [Algebra K E] [Algebra (MvPolynomial ι K) E] [IsScalarTower K (MvPolynomial ι K) E]

private theorem build_test (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E))
    (separate : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Algebra R (Omega E)] [Algebra (FractionRing R) (Omega E)]
      [IsScalarTower R (FractionRing R) (Omega E)],
      Chart (b K ι E).toRingHom (X none) R →
      ∀ y : E, IsIntegral (MvPolynomial ι K) y →
        (∃ a : Omega E, IsIntegral R a ∧ algebraMap E (Omega E) y = t E * a) → y = 0) :
    InfinityTest K ι E := by
  classical
  intro D hd
  obtain ⟨δ, hδ, hγ, hscaled⟩ := scaled_derivations D hd
  obtain ⟨R, _, _, _, _, _, tower, ⟨chart⟩⟩ := exists_chart (b K ι E).toRingHom
    (b_injective K ι E hinj) (X none) prime_X
  refine ⟨Omega E, inferInstance, inferInstance, (integralClosure R (Omega E)).toSubring,
    algebraMap E (Omega E), t E, δ, t_ne_zero E, hδ, ?_, hγ,
    separate R chart, pole_bound K ι E R chart.range⟩
  intro i a ha
  have ht : algebraMap R (Omega E) (chart.j (X none)) = t E :=
    (chart.compat _).trans (b_none K ι E)
  exact dvr_integral_derivative (F := FractionRing R) (chart.j.comp C) (δ i) _
    chart.uniformizer (by rw [ht, hδ])
    (chart.derivative (δ i) (fun p => ⟨_, hscaled i p⟩)) a ha

/-- The estimate only needs independent coordinates, even in a field
transcendental over their fraction field. This version uses the minimal
polynomial after adjoining the independent indeterminate T. -/
theorem infinity_test_of_injective
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E)) : InfinityTest K ι E := by
  apply build_test K ι E hinj
  intro R _ _ _ _ _ _ chart
  exact separation_minpoly K ι E R (FractionRing R) chart hinj

variable [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    [Algebra (MvPolynomial ι K) F] [IsFractionRing (MvPolynomial ι K) F]
    [IsScalarTower (MvPolynomial ι K) F E] [IsGalois F E]

include F in
/-- For the Galois extensions used in the fixed field theorem, a separate
proof of the crucial separation step uses the product of the conjugates. -/
theorem infinity_test : InfinityTest K ι E := by
  let A := MvPolynomial ι K
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  apply build_test K ι E hinj
  intro R _ _ _ _ _ _ chart
  exact separation K ι F E R (FractionRing R) chart hinj

/-- The common fixed field of the affine divisorial inertia groups is
exactly the base rational function field over algebraically closed constants. -/
theorem fixed_by_divisorial_inertia [Fintype ι] [IsAlgClosed K] [IsScalarTower K (MvPolynomial ι K) F]
    (z : E) : (∀ σ ∈ divisorialInertia (MvPolynomial ι K) F E, σ z = z) ↔
      ∃ c : F, algebraMap F E c = z := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  refine ⟨fixed_of_infinity K ι F E (infinity_test K ι F E) z, ?_⟩
  rintro ⟨c, rfl⟩ σ _
  exact σ.commutes c

end ThreePlane.Place
