module

public import ThreeGlobal.ProfileDescent
public import ThreeGlobal.ProfileConsequences
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Enlarging the constant field algebraically

The generic flag fields form an algebraic extension, so their closures
can be identified compatibly with each strict flag coordinate. On the
corresponding solution sets the action over the larger constants embeds
in the action over the smaller constants. In characteristic zero the two
actions have identical ordered-pair orbits.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place ThreePlane.Cover

variable {ι : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Extending the coefficients of a rational function field by an
algebraic extension is algebraic and fixes its chosen variables. -/
theorem cellField_algebraic (K L ι : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (n : ℕ) :
    ∃ (_ : Algebra (CellField K ι n) (CellField L ι n)),
      Algebra.IsAlgebraic (CellField K ι n) (CellField L ι n) ∧
      ∀ t, algebraMap (CellField K ι n) (CellField L ι n) (cellVariables K ι n t) =
        cellVariables L ι n t := by
  let R := CellRing K ι n
  let S := CellRing L ι n
  let F := CellField K ι n
  let J := CellField L ι n
  let : Algebra F J := FractionRing.liftAlgebra R J
  have : IsScalarTower R F J := FractionRing.isScalarTower_liftAlgebra R J
  refine ⟨inferInstance, ?_, fun t => ?_⟩
  · have : Algebra.IsAlgebraic R J :=
      (IsFractionRing.isAlgebraic_iff' R S J).mp inferInstance
    exact ⟨fun x => (IsFractionRing.isAlgebraic_iff R F J).mp
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  · change algebraMap F J (algebraMap R F (MvPolynomial.X t)) =
      algebraMap S J (MvPolynomial.X t)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S J,
      MvPolynomial.algebraMap_def, MvPolynomial.map_X]

end

section

variable {F J E D T : Type} [Field F] [Field J] [Field E] [Field D] [Field T]
    [Algebra F E] [Algebra F D] [Algebra F T]

private theorem image_trans (f : E →ₐ[F] D) (g : D →ₐ[F] T)
    (P : Submodule E (Fin n → E)) :
    fieldImage g (fieldImage f P) = fieldImage (g.comp f) P := by
  conv_lhs => arg 2; unfold fieldImage
  rw [fieldImage_span, Set.image_image]
  rfl

private theorem image_inverse (e : E ≃ₐ[F] D) (P : Submodule E (Fin n → E)) :
    fieldImage e.symm.toAlgHom (fieldImage e.toAlgHom P) = P := by
  rw [image_trans, show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id F E from
    AlgHom.ext fun x => e.symm_apply_apply x]
  change Submodule.span E ((fun x : Fin n → E => x) '' (P : Set _)) = P
  rw [Set.image_id', Submodule.span_eq]

private def transportSolutions (e : E ≃ₐ[F] D) {g : ι → Frame E (Fin n)}
    {h : ι → Frame D (Fin n)} (he : ∀ i j r, h i j r = e (g i j r))
    (a : ι → Fin k → ℕ) (m : ℕ) : ↥(solutions g a m) ≃ ↥(solutions h a m) where
  toFun P := ⟨_, solution_fieldImage e.toAlgHom he P.property⟩
  invFun Q := ⟨_, solution_fieldImage e.symm.toAlgHom
    (fun i j r => by rw [he]; exact (e.symm_apply_apply _).symm) Q.property⟩
  left_inv P := Subtype.ext (image_inverse e P.val)
  right_inv Q := Subtype.ext (image_inverse e.symm Q.val)

variable [Algebra F J] [Algebra J E] [IsScalarTower F J E]

private theorem image_action (e : E ≃ₐ[F] D) (σ : E ≃ₐ[J] E)
    (P : Submodule E (Fin n → E)) :
    fieldImage e.toAlgHom (conjugatePlane σ P) =
      conjugatePlane (e.autCongr (σ.restrictScalars F)) (fieldImage e.toAlgHom P) := by
  rw [conjugatePlane_eq_fieldImage, conjugatePlane_eq_fieldImage]
  change fieldImage e.toAlgHom (fieldImage (σ.restrictScalars F).toAlgHom P) = _
  rw [image_trans, image_trans]
  refine congrArg (fun f => fieldImage f P) (AlgHom.ext fun x => ?_)
  change e (σ x) = e (σ (e.symm (e x)))
  rw [e.symm_apply_apply]

end

/-- The natural comparison over algebraic extensions of the constants.
The group embedding and the equivalence of sheets preserve the action,
and the latter also preserves the numerical profile of every pair. -/
theorem algebraic_comparison (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (n m : ℕ) (a : ι → Fin k → ℕ) :
    ∃ (ψ : (Generic L ι n ≃ₐ[CellField L ι n] Generic L ι n) →*
          (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n))
      (d : ↥(solutions (geometricCell L ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a m)),
      Function.Injective ψ ∧
      (∀ σ P, d (geometricAction L n m a σ P) = geometricAction K n m a (ψ σ) (d P)) ∧
      ∀ P Q, profile (d P) (d Q) = profile P Q := by
  let F := CellField K ι n
  let J := CellField L ι n
  let E := Generic L ι n
  let D := Generic K ι n
  obtain ⟨_, _, hx⟩ := cellField_algebraic K L ι n
  let e := IsAlgClosure.equivOfAlgebraic F J E D
  have he (i : ι) (j r : Fin n) :
      geometricCell K ι n i j r = e (geometricCell L ι n i j r) := by
    rw [geometricCell, geometricCell, cellFrame, cellFrame,
      basisOfColumns_coe, basisOfColumns_coe, lower, lower]
    split
    next h =>
      let t : ↥(strictIndices ι n) := ⟨(i,j,r), h⟩
      rw [cellOver_strict D _ t, cellOver_strict E _ t, ← hx,
        ← IsScalarTower.algebraMap_apply, e.commutes]
    split
    · exact (map_one _).symm
    · exact (map_zero _).symm
  refine ⟨e.autCongr.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F),
    transportSolutions e he a m, e.autCongr.injective.comp (AlgEquiv.restrictScalars_injective F),
    fun σ P => Subtype.ext (image_action e σ P.val), fun P Q => ?_⟩
  exact ordinary_image e.toAlgHom he a m P.val Q.val

/-- All realized off-diagonal profiles are unchanged by an algebraic
extension of the constant field. -/
theorem distinct_eq_of_algebraic (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (n m : ℕ) (a : ι → Fin k → ℕ) :
    distinct K n m a = distinct L n m a := by
  obtain ⟨_, d, _, _, h⟩ := algebraic_comparison K L n m a
  ext c
  constructor
  · rintro ⟨P,Q,hpq,rfl⟩
    obtain ⟨P, rfl⟩ := d.surjective P
    obtain ⟨Q, rfl⟩ := d.surjective Q
    exact ⟨P,Q,fun he => hpq (congrArg d he),(h P Q).symm⟩
  · rintro ⟨P,Q,hpq,rfl⟩
    exact ⟨d P,d Q,d.injective.ne hpq,h P Q⟩

variable [Fintype ι]

/-- One identification of the sheets over which the ordered-pair
orbits agree, including pairs on the diagonal. -/
theorem algebraic_orbits (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (s : Shape a n m) :
    ∃ d : ↥(solutions (geometricCell L ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a m),
      ∀ P Q U V,
        (∃ σ, geometricAction L n m a σ P = U ∧ geometricAction L n m a σ Q = V) ↔
        ∃ τ, geometricAction K n m a τ (d P) = d U ∧ geometricAction K n m a τ (d Q) = d V := by
  obtain ⟨_, d, _, _, h⟩ := algebraic_comparison K L n m a
  refine ⟨d, fun P Q U V => ?_⟩
  rw [orbit_iff s, orbit_iff s, h, h]

/-- Over characteristic-zero constants, the two actions have the same
ordered-pair orbits, so double transitivity is unchanged. -/
theorem twice_iff_of_algebraic (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (s : Shape a n m) :
    Twice (geometricAction K n m a) ↔ Twice (geometricAction L n m a) := by
  rw [twice_iff_subsingleton s, twice_iff_subsingleton s, distinct_eq_of_algebraic K L]

variable {K : Type} [Field K] [CharZero K]

/-- Pass positivity and double transitivity to the algebraic closure of
the constants, and bring full symmetry back to the original field. -/
theorem arithmetic_transfer (s : Shape a n m) :
    ((∃ P, Solution (geometricCell K ι n) a m P) ↔
      ∃ P, Solution (geometricCell (AlgebraicClosure K) ι n) a m P) ∧
    (Twice (geometricAction K n m a) →
      Twice (geometricAction (AlgebraicClosure K) n m a)) ∧
    (Function.Surjective (geometricAction (AlgebraicClosure K) n m a) →
      Function.Surjective (geometricAction K n m a)) := by
  obtain ⟨ψ, d, _, he, _⟩ := algebraic_comparison K (AlgebraicClosure K) n m a
  refine ⟨⟨?_, ?_⟩, (twice_iff_of_algebraic K (AlgebraicClosure K) s).mp, ?_⟩
  · rintro ⟨P,h⟩
    exact ⟨_, (d.symm ⟨P,h⟩).property⟩
  · rintro ⟨P,h⟩
    exact ⟨_, (d ⟨P,h⟩).property⟩
  · intro h p
    obtain ⟨σ, hσ⟩ := h (d.symm.permCongr p)
    refine ⟨ψ σ, Equiv.Perm.ext fun Q => ?_⟩
    obtain ⟨P, rfl⟩ := d.surjective Q
    rw [← he, hσ, Equiv.permCongr_apply, Equiv.apply_symm_apply]
    rfl

end ThreePlane.Profile
