module

public import ThreeGlobal.Every

/-!
# A normal trait chart from geometric finiteness

Finiteness of the height-one geometric solution sets supplies finiteness
of the whole proper pullback over the base stalk. The common parameter
family then gives the normal domain and freeness in any rank.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait ThreePlane.Place
open AlgebraicGeometry CategoryTheory MvPolynomial

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- The only finiteness input concerns geometric points, while the conclusion
models the full scheme over the height-one local ring. -/
theorem normal_trait_of_finite (shape : Shape a n m)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (fin : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 →
        Finite ↥(solutions (cellFrame (cellOver L x)) a m))
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ IsDomain S ∧
        IsIntegrallyClosed S ∧ Nonempty (Chart (schubertMap K n m a) b S) := by
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  let F := IsLocalRing.ResidueField (Ring b)
  let L := AlgebraicClosure F
  let : Algebra (Ring b) L := ((algebraMap F L).comp (IsLocalRing.residue (Ring b))).toAlgebra
  have : IsLocalHom (algebraMap (Ring b) L) :=
    RingHom.isLocalHom_comp (algebraMap F L) (IsLocalRing.residue (Ring b))
  obtain ⟨_, x, hx, hL⟩ := residue_coordinates b ht L
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← hL] at hs
  have hf := isFinite_stalk_of_finite_lifts (schubertMap K n m a) b (L := L)
    ((fieldLifts hs shape.size).finite_iff.mpr (fin L x hx))
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj shape.size (generic_rows K n m a) positive
  obtain ⟨D, _, _, _, j, r, over, fac⟩ := schubert_parametrized shape positive b ht
  obtain ⟨S, _, _, hfin, free, _, dom, normal, chart⟩ :=
    finite_normal_chart_of_family (schubertMap K n m a) b j r over fac
  exact ⟨S, inferInstance, inferInstance, hfin, free, dom, normal, chart⟩

end ThreePlane.Duality
