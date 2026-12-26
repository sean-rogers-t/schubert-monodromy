module

public import ThreeGlobal.AffineDerivative
public import ThreeGlobal.Coordinates

/-!
# A reduction to the behavior at infinity

The remaining test makes no reference to flags, inertia, or descent.
It concerns a rescaling of the coordinate derivatives and a ring
in which poles can be cleared by powers of one element.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place
open MvPolynomial

variable (K ι F E : Type) [Field K] [Field F] [Field E]
    [Algebra K E] [Algebra (MvPolynomial ι K) E]

/-- A sufficient infinity estimate. For each extension D of the ordinary
partials, find a common regular ring for their rescalings. Separation and
the pole bound are required even on elements with nontrivial inertia.
Use the full integral closure at infinity rather than one arbitrary place. -/
def InfinityTest : Prop :=
  ∀ D : ι → Derivation K E E, (∀ i (a : MvPolynomial ι K),
      D i (algebraMap (MvPolynomial ι K) E a) =
        algebraMap (MvPolynomial ι K) E (pderiv i a)) →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (O : Subring Ω)
      (γ : E →+* Ω) (t : Ω) (δ : ι → Derivation K Ω Ω),
      t ≠ 0 ∧ (∀ i, δ i t = 0) ∧ (∀ i, ∀ a ∈ O, δ i a ∈ O) ∧
      (∀ i y, δ i (γ y) = t⁻¹ * γ (D i y)) ∧
      (∀ y : E, IsIntegral (MvPolynomial ι K) y → (∃ a ∈ O, γ y = t * a) → y = 0) ∧
      ∀ y : E, IsIntegral (MvPolynomial ι K) y → ∃ m : ℕ, t ^ m * γ y ∈ O

private theorem on_variables [DecidableEq ι] (D : ι → Derivation K E E)
    (hd : ∀ i (a : MvPolynomial ι K), D i (algebraMap (MvPolynomial ι K) E a) =
      algebraMap (MvPolynomial ι K) E (pderiv i a)) (i j : ι) :
    D i (algebraMap (MvPolynomial ι K) E (X j)) = if i = j then 1 else 0 := by
  rw [hd, pderiv_X]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

variable [CharZero K] [CharZero E] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    [Algebra (MvPolynomial ι K) F] [IsFractionRing (MvPolynomial ι K) F]
    [IsScalarTower (MvPolynomial ι K) F E] [IsScalarTower K (MvPolynomial ι K) F]
    [IsScalarTower K (MvPolynomial ι K) E] [IsGalois F E] [Fintype ι]

/-- Unconditional affine part: coordinate partial derivatives exist
on E and preserve the ring of integral inertia-fixed elements. -/
theorem polynomial_affine_stability :
    ∃ D : ι → Derivation K E E, (∀ i (a : MvPolynomial ι K),
      D i (algebraMap (MvPolynomial ι K) E a) =
        algebraMap (MvPolynomial ι K) E (pderiv i a)) ∧
      ∀ i, ∀ y ∈ affineFixedRing (MvPolynomial ι K) F E,
        D i y ∈ affineFixedRing (MvPolynomial ι K) F E := by
  classical
  let A := MvPolynomial ι K
  let x (j : ι) := algebraMap A E (X j)
  obtain ⟨D,hD⟩ := polynomial_partials K ι F E
  have coord := on_variables K ι E D hD
  have hx (i : ι) : x i ∈ Set.range (algebraMap F E) :=
    ⟨algebraMap A F (X i), (IsScalarTower.algebraMap_apply A F E _).symm⟩
  exact ⟨D, hD, affine_stable x D (algebraic_over_coordinates K ι F E) coord hx
    (fun i a => ⟨pderiv i a,(hD i a).symm⟩) (algebraMap K A)⟩

/-- Clear a polynomial denominator before using the infinity estimate.
The algebraically closed constant field is needed for the descent step. -/
theorem fixed_of_infinity [IsAlgClosed K] (test : InfinityTest K ι E)
    (z : E) (fixed : ∀ σ ∈ divisorialInertia (MvPolynomial ι K) F E, σ z = z) :
    ∃ c : F, algebraMap F E c = z := by
  classical
  let A := MvPolynomial ι K
  let x (i : ι) := algebraMap A E (X i)
  let S := affineFixedRing A F E
  obtain ⟨D,hD,stable⟩ := polynomial_affine_stability K ι F E
  have coord := on_variables K ι E D hD
  have hx (i : ι) : x i ∈ Set.range (algebraMap F E) :=
    ⟨algebraMap A F (X i), (IsScalarTower.algebraMap_apply A F E _).symm⟩
  obtain ⟨Ω,_,_,O,γ,t,δ,ne,const,reg,scale,zero,poles⟩ := test D hD
  have alg : IsAlgebraic A z := (IsFractionRing.isAlgebraic_iff A F E).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨a,ha,hi⟩ := alg.exists_integral_multiple
  rw [Algebra.smul_def] at hi
  have mem : algebraMap A E a * z ∈ S := by
    refine ⟨hi,fun σ hσ => ?_⟩
    rw [IsScalarTower.algebraMap_apply A F E,map_mul,σ.commutes,fixed σ hσ]
  obtain ⟨m,bound⟩ := poles _ hi
  obtain ⟨c,hc⟩ := scaled_descent D x (algebraic_over_coordinates K ι F E) coord S O γ t δ
    stable reg ne const scale (fun y hy => zero y hy.1) F hx mem bound
  refine ⟨c / algebraMap A F a, ?_⟩
  have inj := (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  have ha' : algebraMap F E (algebraMap A F a) ≠ 0 := by
    intro he
    exact ha (inj (by simpa only [Function.comp_apply,map_zero] using he))
  rw [map_div₀,hc,IsScalarTower.algebraMap_apply A F E,mul_comm, mul_div_cancel_right₀ _ ha']

end ThreePlane.Place
