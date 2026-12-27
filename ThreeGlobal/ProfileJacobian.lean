module

public import ThreeGlobal.Coordinates
public import Schubert.DetectTranscendence
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.FieldTheory.Separable

/-!
# A Jacobian criterion for profile polynomials

A derivation separating one member of a family from the others detects
its transcendence over the field they generate. In rational function
fields the formal partials represent each such test by a linear form
on Jacobian rows.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open MvPolynomial

variable {K F α σ : Type*} [Field K] [Field F] [Algebra K F]

/-- A derivation vanishing on the generators kills every element
algebraic over them, by separability of its minimal polynomial. -/
private theorem transcendental_of_derivative [CharZero F] {s : Set F} {x : F}
    (D : Derivation K F F) (hs : ∀ t ∈ s, D t = 0) (hx : D x ≠ 0) :
    Transcendental (Algebra.adjoin K s) x := by
  apply IntermediateField.transcendental_adjoin_iff.mp
  let L := IntermediateField.adjoin K s
  have vanishes (u : L) : D (algebraMap L F u) = 0 := by
    refine IntermediateField.adjoin_induction K (motive := fun t _ => D t = 0)
      hs D.map_algebraMap ?_ ?_ ?_ u.property
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro a _ ha
      rw [D.leibniz_inv, ha, smul_zero]
    · intro a b _ _ ha hb
      rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  let d : F →ₗ[L] F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := by
        intro u t
        change D (u • t) = u • D t
        rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, vanishes, smul_zero,
          add_zero, smul_eq_mul] }
  let D' : Derivation L F F := Derivation.mk' d D.leibniz
  intro h
  have hi : IsIntegral L x := h.isIntegral
  have hn := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval L x)
  have hz := D'.map_aeval (minpoly L x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hz
  exact hx ((mul_eq_zero.mp hz.symm).resolve_left hn)

private theorem algebraicIndependent_iff_separating_derivations [CharZero F] (x : α → F) :
    AlgebraicIndependent K x ↔ ∀ i, ∃ D : Derivation K F F,
      D (x i) ≠ 0 ∧ ∀ j, j ≠ i → D (x j) = 0 := by
  constructor
  · intro h i
    let L := IntermediateField.adjoin K (x '' {i}ᶜ)
    have ht : Transcendental L (x i) :=
      IntermediateField.transcendental_adjoin_iff.mpr (h.transcendental_adjoin (by simp))
    obtain ⟨D, hD⟩ := Schubert.Derivative.detect_transcendence (x i) ht
    refine ⟨D.restrictScalars K, hD.trans_ne one_ne_zero, fun j hj => ?_⟩
    have hj' : x j ∈ L := IntermediateField.subset_adjoin K _ ⟨j, hj, rfl⟩
    exact D.map_algebraMap (⟨x j, hj'⟩ : L)
  · intro h
    refine algebraicIndependent_of_finite_type' (algebraMap K F).injective ?_
    intro s _ _ i hi
    obtain ⟨D, hn, hz⟩ := h i
    apply transcendental_of_derivative D _ hn
    rintro _ ⟨j, hj, rfl⟩
    exact hz j (ne_of_mem_of_not_mem hj hi)

private theorem linearIndependent_iff_separating_forms {V : Type*}
    [AddCommGroup V] [Module F V] (x : α → V) :
    LinearIndependent F x ↔ ∀ i, ∃ l : V →ₗ[F] F,
      l (x i) ≠ 0 ∧ ∀ j, j ≠ i → l (x j) = 0 := by
  rw [linearIndependent_iff_notMem_span]
  constructor
  · intro h i
    obtain ⟨l, hn, hz⟩ := Submodule.exists_le_ker_of_notMem (h i)
    exact ⟨l, hn, fun j hj => hz (Submodule.subset_span ⟨j, ⟨Set.mem_univ j, hj⟩, rfl⟩)⟩
  · intro h i hi
    obtain ⟨l, hn, hz⟩ := h i
    have hker : Submodule.span F (x '' (Set.univ \ {i})) ≤ LinearMap.ker l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact hz j hj.2
    exact hn (hker hi)

private theorem exists_form_on_axes [DecidableEq σ] (f : σ → F) :
    ∃ l : (σ → F) →ₗ[F] F, ∀ i, l (Pi.single i 1) = f i := by
  have h := Pi.linearIndependent_single_one σ F
  obtain ⟨l, hl⟩ := ((Finsupp.linearCombination F f).comp h.repr).exists_extend
  refine ⟨l, fun i => ?_⟩
  let e : ↥(Submodule.span F (Set.range fun j : σ => Pi.single j (1 : F))) :=
    ⟨Pi.single i 1, Submodule.subset_span ⟨i, rfl⟩⟩
  have he := DFunLike.congr_fun hl e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.repr_eq_single i e rfl,
    Finsupp.linearCombination_single, one_smul] at he
  exact he

/-- The chain rule on the polynomial subalgebra, allowing arbitrarily
many variables by extending a linear form from the coordinate axes. -/
private theorem derivative_as_form [DecidableEq σ] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F] (G : Derivation K F (σ → F))
    (hG : ∀ i : σ, G (algebraMap (MvPolynomial σ K) F (X i)) = Pi.single i 1)
    (D : Derivation K F F) :
    ∃ l : (σ → F) →ₗ[F] F, ∀ p : MvPolynomial σ K,
      l (G (algebraMap _ F p)) = D (algebraMap _ F p) := by
  let A := MvPolynomial σ K
  obtain ⟨l, hl⟩ := exists_form_on_axes (fun i : σ => D (algebraMap A F (X i)))
  have he : (l.compDer G).compAlgebraMap A = D.compAlgebraMap A := by
    apply MvPolynomial.derivation_ext
    intro i
    change l (G (algebraMap (MvPolynomial σ K) F (X i))) = D (algebraMap A F (X i))
    rw [hG, hl]
  exact ⟨l, Derivation.congr_fun he⟩

private theorem criterion_of_gradient [CharZero F] [DecidableEq σ]
    [Algebra (MvPolynomial σ K) F] [IsScalarTower K (MvPolynomial σ K) F]
    (G : Derivation K F (σ → F))
    (hG : ∀ i : σ, G (algebraMap (MvPolynomial σ K) F (X i)) = Pi.single i 1)
    (p : α → MvPolynomial σ K) :
    AlgebraicIndependent K (fun i => algebraMap (MvPolynomial σ K) F (p i)) ↔
      LinearIndependent F (fun i => G (algebraMap (MvPolynomial σ K) F (p i))) := by
  rw [algebraicIndependent_iff_separating_derivations, linearIndependent_iff_separating_forms]
  constructor
  · intro h i
    obtain ⟨D, hn, hz⟩ := h i
    obtain ⟨l, hl⟩ := derivative_as_form G hG D
    exact ⟨l, (hl _).trans_ne hn, fun j hj => (hl _).trans (hz j hj)⟩
  · intro h i
    obtain ⟨l, hn, hz⟩ := h i
    exact ⟨l.compDer G, hn, hz⟩

/-- Over a characteristic-zero field a polynomial family is algebraically
independent precisely when its Jacobian has linearly independent rows
over the rational function field. Neither index type needs to be finite. -/
theorem algebraicIndependent_iff_linearIndependent_jacobian [CharZero K]
    (p : α → MvPolynomial σ K) :
    AlgebraicIndependent K p ↔
      LinearIndependent (FractionRing (MvPolynomial σ K))
        (fun i j => algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
          (pderiv j (p i))) := by
  classical
  let A := MvPolynomial σ K
  let L := FractionRing A
  let u := IsScalarTower.toAlgHom K A L
  have inj : Function.Injective u := IsFractionRing.injective A L
  have h : AlgebraicIndependent K p ↔ AlgebraicIndependent K (u ∘ p) :=
    ⟨fun hp => hp.map' inj, AlgebraicIndependent.of_comp u⟩
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨D, hD⟩ := Place.polynomial_partials K σ L L
  let G : Derivation K L (σ → L) :=
    Derivation.mk' (LinearMap.pi (fun i => (D i).toLinearMap))
      (fun a b => funext fun i => (D i).leibniz a b)
  have he (f : MvPolynomial σ K) :
      G (algebraMap A L f) = fun j => algebraMap A L (pderiv j f) :=
    funext fun j => hD j f
  have hG (i : σ) : G (algebraMap A L (X i)) = Pi.single i 1 := by
    rw [he]
    funext j
    by_cases hij : i = j
    · subst j
      simp
    · rw [pderiv_X_of_ne hij, map_zero, Pi.single_eq_of_ne (Ne.symm hij)]
  refine h.trans ((criterion_of_gradient G hG p).trans ?_)
  exact iff_of_eq (congrArg (fun v => LinearIndependent L v) (funext fun i => he (p i)))

end ThreePlane.Profile
