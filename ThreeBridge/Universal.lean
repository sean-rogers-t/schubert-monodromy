module

public import ThreeBridge.Affine

/-!
# The incidence of the universal full flag cells

Every occurrence of the solution variety below is the closed subscheme
in the actual product with Grass, obtained from the adjugate rows of
the same unitriangular matrix of variables. Its generic action is on
the set of unmarked subspaces over the algebraic closure of the cell field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open Cover AlgebraicGeometry ThreePlane.Trait MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

/-- The unmarked universal incidence restricted to the product of big cells. -/
abbrev SchubertIncidence (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  family (universalRows K n a m) m

abbrev schubertMap (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  projection (universalRows K n a m) m

def specialMap (K : Type) [Field K] [Algebra K L] (x : ↥(strictIndices ι n) → L) :
    CellRing K ι n →+* GaugeField L ι n :=
  (algebraMap L (GaugeField L ι n)).comp (aeval (R := K) x).toRingHom

theorem special_ker :
    RingHom.ker (specialMap K x) = (aeval (R := K) x).ker := by
  ext v
  change algebraMap L (GaugeField L ι n) ((aeval (R := K) x) v) = 0 ↔
    aeval (R := K) x v = 0
  exact map_eq_zero_iff _ (algebraMap L (GaugeField L ι n)).injective

theorem special_prime : affine_prime (specialMap K x) =
    affine_prime (aeval (R := K) x).toRingHom := by
  apply PrimeSpectrum.ext
  rw [affine_prime_ideal, affine_prime_ideal, special_ker]

theorem specRows {R T : Type} [CommRing R] [Field T] {g : ι → Frame T (Fin n)}
    {M : ArrayRows ι k n R} (f : R →+* T) (h : RowSpans g a m (baseRows M f)) :
    AtFlags M (Spec.map (CommRingCat.ofHom f)) g a m := by
  unfold AtFlags specRing
  rw [Spec.preimage_map]
  exact h

theorem special_rows (K : Type) [Field K] [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    AtFlags (universalRows K n a m) (Spec.map (CommRingCat.ofHom (specialMap K x)))
      (cellFrame (extendCell x)) a m :=
  specRows _ (rowSpans_extendCell x a m)

theorem generic_rows (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    AtFlags (universalRows K n a m)
      (Spec.map (CommRingCat.ofHom (algebraMap (CellRing K ι n)
        (AlgebraicClosure (CellField K ι n))))) (geometricCell K ι n) a m :=
  specRows _ (rowSpans_geometricCell K n a m)

theorem atFlags_change {R T : Type} [CommRing R] [Field T] {g g' : ι → Frame T (Fin n)}
    {M : ArrayRows ι k n R} {y : Spec ↧T ⟶ Spec ↧R}
    (he : steps g a m = steps g' a m) (hs : AtFlags M y g a m) : AtFlags M y g' a m := by
  intro z
  have he' : Solution.subspaces g a m z = Solution.subspaces g' a m z := by
    unfold Solution.subspaces
    rw [he]
  rw [← he']
  exact hs z

variable [CharZero K] [Fintype ι]

/-- From one height-one critical plane to a transposition on the geometric
generic solution planes. Integrality of the source and normality of the
indicated stalks are explicit hypotheses. -/
theorem universal_swap [IsIntegral (SchubertIncidence K n m a)]
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)
    (normal : ∀ t : SchubertIncidence K n m a,
      schubertMap K n m a t = affine_prime (aeval (R := K) x).toRingHom →
      IsIntegrallyClosed ((SchubertIncidence K n m a).presheaf.stalk t))
    {H : Submodule (GaugeField L ι n) (Fin n → GaugeField L ι n)}
    (h : Solution (cellFrame (extendCell x)) a m H)
    (c : Critical H (steps (cellFrame (extendCell x)) a m)) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have hs := atFlags_change he (special_rows K x a m)
  rw [he] at c
  exact affine_swap (specialMap K x) (by rw [special_ker, ht])
    (by rw [special_prime]; exact normal) shape (positive_geometric shape positive) d hk
    hs (generic_rows K n m a) (fixedEntries_geometricCell K ι n) positive
    ((solution_change he).mp h) c

end ThreePlane.Bridge
