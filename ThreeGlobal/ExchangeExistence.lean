module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nullstellensatz

/-!
# Finite certificates for polynomial systems

A proper ideal has a common zero in a finite extension of the coefficient
field. A power basis encodes all coordinates using a single parameter.
For checking the resulting polynomial identities, any nonconstant
polynomial works as the modulus. No irreducibility test is required.
-/

@[expose] public section
namespace ThreePlane.Compute

open MvPolynomial

variable {F σ : Type} [Field F] [Fintype σ]

private theorem witness_of_proper [CharZero F] (p : List (MvPolynomial σ F))
    (hp : Ideal.span (Set.range p.get) ≠ ⊤) :
    ∃ (h : Polynomial F) (y : σ → Polynomial F), 0 < h.natDegree ∧
      ∀ f ∈ p, h ∣ aeval y f := by
  obtain ⟨M, hM, he⟩ := Ideal.exists_le_maximal _ hp
  let L := MvPolynomial σ F ⧸ M
  let : Field L := Ideal.Quotient.field M
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  let b := Field.powerBasisOfFiniteOfSeparable F L
  let π : MvPolynomial σ F →ₐ[F] L := Ideal.Quotient.mkₐ F M
  choose y hy using fun i : σ => b.exists_eq_aeval' (π (X i))
  refine ⟨minpoly F b.gen, y, minpoly.natDegree_pos b.isIntegral_gen, ?_⟩
  intro f hf
  have eq : (Polynomial.aeval b.gen).comp (aeval y) = π := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, hy]
  rw [minpoly.dvd_iff, ← AlgHom.comp_apply, eq]
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  exact he (Ideal.subset_span (List.mem_iff_get.mp hf))

variable (E : Type) [Field E] [Algebra F E] [IsAlgClosed E]

/-- A finite polynomial system has a zero over any algebraically closed
extension precisely when the ideal it generates is proper. -/
private theorem point_iff_proper (p : List (MvPolynomial σ F)) :
    (∃ x : σ → E, ∀ f ∈ p, aeval x f = 0) ↔ Ideal.span (Set.range p.get) ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ h
    have he : Ideal.span (Set.range p.get) ≤ RingHom.ker (aeval x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hx _ (List.get_mem p i)
    have h1 : aeval x (1 : MvPolynomial σ F) = 0 := he (h.symm ▸ Submodule.mem_top)
    exact one_ne_zero ((map_one _).symm.trans h1)
  · intro hp
    obtain ⟨M, hM, he⟩ := Ideal.exists_le_maximal _ hp
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal E hM
    refine ⟨x, ?_⟩
    intro f hf
    rw [← mem_vanishingIdeal_singleton_iff]
    exact he (Ideal.subset_span (List.mem_iff_get.mp hf))

/-- A positive certificate consists of polynomial coordinates in one
parameter and a common nonconstant divisor of the substituted equations. -/
theorem positive_iff [CharZero F] (p : List (MvPolynomial σ F)) :
    (∃ x : σ → E, ∀ f ∈ p, aeval x f = 0) ↔
    ∃ (h : Polynomial F) (y : σ → Polynomial F), 0 < h.natDegree ∧
      ∀ f ∈ p, h ∣ aeval y f := by
  constructor
  · exact fun hx => witness_of_proper p ((point_iff_proper E p).mp hx)
  · rintro ⟨h, y, hd, hy⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero E h
      (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
    refine ⟨fun i => Polynomial.aeval z (y i), ?_⟩
    intro f hf
    obtain ⟨q, hq⟩ := hy f hf
    rw [← comp_aeval_apply, hq, map_mul, hz, zero_mul]

/-- A negative certificate is a linear combination of the given equations
equal to one. Repeated equations and the empty list are allowed. -/
theorem negative_iff (p : List (MvPolynomial σ F)) :
    (¬ ∃ x : σ → E, ∀ f ∈ p, aeval x f = 0) ↔
    ∃ g : Fin p.length → MvPolynomial σ F, (∑ i, g i * p.get i) = 1 := by
  rw [point_iff_proper E, ne_eq, not_not, Ideal.eq_top_iff_one,
    Ideal.mem_span_range_iff_exists_fun]

end ThreePlane.Compute
