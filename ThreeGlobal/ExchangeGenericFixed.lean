module

public import ThreeGlobal.ExchangeGenericTower
public import ThreeGlobal.ExchangeBridge
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Realizing arithmetic permutations while fixing the algebraic constants

Keep the coefficient embedding as well as the flag coordinates when
identifying the two algebraic closures. The rank characterization
then applies to this particular identification of the labeled points.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Cover ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K L ι : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem cells (K L ι : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (n : ℕ) :
    ∃ (_ : Algebra (CellField K ι n) (CellField L ι n)),
      Algebra.IsAlgebraic (CellField K ι n) (CellField L ι n) ∧
      (∀ x, algebraMap (CellField K ι n) (CellField L ι n) (algebraMap K (CellField K ι n) x) =
        algebraMap L (CellField L ι n) (algebraMap K L x)) ∧
      ∀ t, algebraMap (CellField K ι n) (CellField L ι n) (cellVariables K ι n t) =
        cellVariables L ι n t := by
  let R := CellRing K ι n
  let S := CellRing L ι n
  let F := CellField K ι n
  let J := CellField L ι n
  let : Algebra F J := FractionRing.liftAlgebra R J
  have : IsScalarTower R F J := FractionRing.isScalarTower_liftAlgebra R J
  refine ⟨inferInstance, ?_, fun x => ?_, fun t => ?_⟩
  · have : Algebra.IsAlgebraic R J :=
      (IsFractionRing.isAlgebraic_iff' R S J).mp inferInstance
    exact ⟨fun x => (IsFractionRing.isAlgebraic_iff R F J).mp
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  · rw [IsScalarTower.algebraMap_apply K R F, ← IsScalarTower.algebraMap_apply R F J,
      IsScalarTower.algebraMap_apply R S J, IsScalarTower.algebraMap_apply L S J]
    change algebraMap S J (algebraMap R S (MvPolynomial.C x)) =
      algebraMap S J (MvPolynomial.C (algebraMap K L x))
    rw [MvPolynomial.algebraMap_def,MvPolynomial.map_C]
  change algebraMap F J (algebraMap R F (MvPolynomial.X t)) =
    algebraMap S J (MvPolynomial.X t)
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S J,
    MvPolynomial.algebraMap_def, MvPolynomial.map_X]

end

private theorem over_closed {F L E : Type} [Field F] [Field L] [Field E] [IsAlgClosed L]
    [Algebra L F] [Algebra F E] [Algebra L E] [IsScalarTower L F E]
    (σ : E ≃ₐ[F] E) (x : E) (hx : IsAlgebraic L x) :
    σ x = x := by
  have mem := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L E),
    IntermediateField.mem_bot] at mem
  obtain ⟨y,rfl⟩ := mem
  rw [IsScalarTower.algebraMap_apply L F E,σ.commutes]

omit [CharZero K] in
private theorem fixes {F J E D L : Type} [Field F] [Field J] [Field E] [Field D] [Field L]
    [Algebra K L] [IsAlgClosed L] [Algebra K F] [Algebra F J] [Algebra L J]
    [Algebra F D] [Algebra K D] [IsScalarTower K F D] [Algebra J E] [Algebra L E]
    [Algebra F E] [IsScalarTower F J E] [IsScalarTower L J E]
    (base : ∀ x, algebraMap F J (algebraMap K F x) = algebraMap L J (algebraMap K L x))
    (e : E ≃ₐ[F] D) (σ : E ≃ₐ[J] E) (x : D) (hx : IsAlgebraic K x) :
    e.autCongr (σ.restrictScalars F) x = x := by
  let : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (fun t => by
    change algebraMap L E (algebraMap K L t) = algebraMap F E (algebraMap K F t)
    rw [IsScalarTower.algebraMap_apply L J E,IsScalarTower.algebraMap_apply F J E,base])
  have he : IsAlgebraic K (e.symm x) :=
    (isAlgebraic_algHom_iff (e.symm.restrictScalars K).toAlgHom e.symm.injective).mpr hx
  change e (σ (e.symm x)) = x
  rw [over_closed σ _ (he.tower_top L),e.apply_symm_apply]

include s in
private theorem direct [Algebra (CellField K ι n) (Generic L ι n)]
    (e : Generic L ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (he : ∀ i j r, geometricCell K ι n i j r = e (geometricCell L ι n i j r)) :
    ∃ d : ↥(solutions (geometricCell L ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a m),
      SameAction (geometricAction L n m a) (geometricAction K n m a) d ∧
      ∀ P, (d P).val = fieldImage e.toAlgHom P.val := by
  let d : ↥(solutions (geometricCell L ι n) a m) → ↥(solutions (geometricCell K ι n) a m) :=
    fun P => ⟨_,solution_fieldImage e.toAlgHom he P.property⟩
  have hp (P Q) : profile (d P) (d Q) = profile P Q := ordinary_image e.toAlgHom he a m P.val Q.val
  have inj : Function.Injective d := by
    intro P Q eq
    have same : profile P P = profile P Q := by rw [← hp P P,← hp P Q,eq]
    obtain ⟨_,u,v⟩ := (orbit_iff s P P P Q).mpr same
    exact u.symm.trans v
  have := (geometric_cell_finite K s).1
  have := (geometric_cell_finite L s).1
  let f := Equiv.ofBijective d ((Nat.bijective_iff_injective_and_card d).mpr
    ⟨inj,arithmetic_degree s L K⟩)
  have ranks : SameRanks Subtype.val Subtype.val f := SameRanks.of_fieldImage e.toAlgHom (fun _ => rfl)
  exact ⟨f,ranks.flag_action s,fun _ => rfl⟩

include s in
/-- The arithmetic and geometric permutation images agree inside the
same permutation group. Each arithmetic action is realized by an
automorphism fixing every algebraic constant, simultaneously on the
solution planes and the geometric incidence points. -/
theorem arithmetic_fixed_constants (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) :
    ∃ τ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
      (∀ x : Generic K ι n, IsAlgebraic K x → τ x = x) ∧
      geometricAction K n m a τ = geometricAction K n m a σ ∧
      incidenceAction K n m a τ = incidenceAction K n m a σ := by
  let L := AlgebraicClosure K
  let F := CellField K ι n
  let J := CellField L ι n
  let E := Generic L ι n
  let D := Generic K ι n
  obtain ⟨_, _, base, hx⟩ := cells K L ι n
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
  obtain ⟨d,h,atPlane⟩ := direct s e he
  obtain ⟨u,hu⟩ := h.backward σ
  let τ := e.autCongr (u.restrictScalars F)
  have eq : geometricAction K n m a τ = geometricAction K n m a σ := by
    apply Equiv.Perm.ext
    intro Q
    obtain ⟨P,rfl⟩ := d.surjective Q
    rw [← hu]
    apply Subtype.ext
    change conjugatePlane τ (d P).val = _
    rw [atPlane,atPlane]
    exact image_conjugate e.toAlgHom u τ (fun z => by
      change e (u (e.symm (e z))) = e (u z)
      rw [e.symm_apply_apply]) P.val
  refine ⟨τ,fixes base e u,eq,?_⟩
  apply Equiv.Perm.ext
  intro X
  apply (fieldLifts (generic_rows K n m a) s.size).injective
  rw [incidence_equivariant,incidence_equivariant,eq]

end ThreePlane.Place
