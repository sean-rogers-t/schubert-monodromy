module

public import ThreeBridge.Census

/-!
# Detecting branch on the full flag cells by a drop of one geometric solution

Both numbers count actual distinct planes over algebraically closed fields.
The equality holds at every cell parameter of height one under the stated
integrality and positivity assumptions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open ThreePlane.Affine ThreePlane.Frame
open AlgebraicGeometry ThreePlane.Trait Cover MvPolynomial
open scoped Classical

section Affine

variable {R L ι : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)}
    {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [Fintype ι] {E F : Type} [Field F] [Field E] [Algebra R F]
    [Algebra R E] [Algebra F E] [IsScalarTower R F E] [IsAlgClosed E] [CharZero F]
    [IsFractionRing R F] [IsAlgClosure F E] {g₀ : ι → Frame E (Fin n)}

include F in
theorem affine_comparison
    (y : R →+* L) (ht : (RingHom.ker y).height = 1)
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (Spec.map (CommRingCat.ofHom y)) g a m)
    (hg : AtFlags M (Spec.map (CommRingCat.ofHom (algebraMap R E))) g₀ a m)
    (hp : ∃ P, Solution g₀ a m P) :
    FiberComparison (Nat.card ↥(solutions g₀ a m)) (Nat.card ↥(solutions g a m))
      (Branch (projection M m) (Spec.map (CommRingCat.ofHom y)))
      (IsIntegral (family M m) ∨ Parametrized (projection M m) (affine_prime y)) := by
  have inj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  have surj := projection_surjective inj shape.size hg hp
  obtain ⟨b, _, _, _, _, _, _, _, _, hs', hg'⟩ := affine_point F E y ht
  have hb : b = affine_prime y := (point_closed b L).symm.trans
    (congrArg (fun v : Spec ↧L ⟶ Spec ↧R ↦ v (IsLocalRing.closedPoint L)) hs')
  rw [← hs'] at hs ⊢
  rw [← hg'] at hg
  rw [← hb]
  exact family_comparison (F := F) shape w d hk hs hg

end Affine

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L} [CharZero K] [Fintype ι]
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)

include shape hk positive ht

/-- There is a finite nonempty set of solutions on every geometric
height-one fiber. This assertion needs no assumption on the source. -/
theorem special_solutions_pos :
    0 < Nat.card ↥(solutions (cellFrame (extendCell x)) a m) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have inj : Function.Injective (algebraMap (CellRing K ι n) (AlgebraicClosure (CellField K ι n))) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj shape.size (generic_rows K n m a) positive
  refine Nat.card_pos_iff.mpr ⟨solutions_nonempty_of_surjective (special_rows K x a m) shape.size, ?_⟩
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  exact ((solutions_finite shape (positive_geometric shape positive) d hk).subset
    (fun _ h => (solution_change he).mp h)).to_subtype

/-- A bound without source assumptions and two sufficient conditions for equality. -/
theorem universal_comparison :
    FiberComparison (Nat.card ↥(solutions (geometricCell K ι n) a m))
      (Nat.card ↥(solutions (cellFrame (extendCell x)) a m)) (FlagBranch K a m x)
      (IsIntegral (SchubertIncidence K n m a) ∨
        Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have hs := atFlags_change he (special_rows K x a m)
  have eq : solutions (cellFrame (extendCell x)) a m = solutions (mixed _ hu.diagonal) a m :=
    Set.ext fun _ => solution_change he
  rw [eq, ← special_prime]
  exact affine_comparison (F := CellField K ι n) (specialMap K x) (by rw [special_ker, ht])
    shape (positive_geometric shape positive) d hk hs (generic_rows K n m a) positive

theorem generic_solutions_pos :
    0 < Nat.card ↥(solutions (geometricCell K ι n) a m) :=
  (universal_comparison shape hk positive ht).pos

/-- There can never be more than one fewer solution. -/
theorem universal_census_le :
    Nat.card ↥(solutions (geometricCell K ι n) a m) ≤
      Nat.card ↥(solutions (cellFrame (extendCell x)) a m) +
        if FlagBranch K a m x then 1 else 0 :=
  (universal_comparison shape hk positive ht).le

/-- Every strict drop is by exactly one and implies branch. This direction
is independent of integrality, normality and parametrization. -/
theorem flagBranch_of_card_lt
    (drop : Nat.card ↥(solutions (cellFrame (extendCell x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m)) :
    FlagBranch K a m x ∧ Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (extendCell x)) a m) + 1 := by
  have bound := universal_census_le shape hk positive ht
  split at bound
  next hb => exact ⟨hb, le_antisymm bound drop⟩
  next => exact False.elim (drop.not_ge (by rwa [add_zero] at bound))

/-- A single family covering the stalks suffices in place of source integrality. -/
theorem parameter_census
    (param : Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom)) :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (extendCell x)) a m) +
        if FlagBranch K a m x then 1 else 0 :=
  (universal_comparison shape hk positive ht).eq (Or.inr param)

variable [IsIntegral (SchubertIncidence K n m a)]

/-- The count changes by the indicator of the intrinsic branch test. -/
theorem universal_census :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (extendCell x)) a m) +
        if FlagBranch K a m x then 1 else 0 :=
  (universal_comparison shape hk positive ht).eq (Or.inl inferInstance)

theorem flagBranch_iff_card_lt :
    FlagBranch K a m x ↔ Nat.card ↥(solutions (cellFrame (extendCell x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  rw [universal_census shape hk positive ht]
  by_cases hb : FlagBranch K a m x
  · rw [ite_eq_left hb]
    exact iff_of_true hb (Nat.lt_succ_self _)
  rw [ite_eq_right hb, add_zero]
  exact iff_of_false hb (lt_irrefl _)

/-- A smaller geometric fiber detects a transposition once normality of
the total space at its points is available. -/
theorem swap_of_card_lt
    (normal : ∀ t : SchubertIncidence K n m a,
      schubertMap K n m a t = affine_prime (aeval (R := K) x).toRingHom →
      IsIntegrallyClosed ((SchubertIncidence K n m a).presheaf.stalk t))
    (drop : Nat.card ↥(solutions (cellFrame (extendCell x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m)) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) :=
  branch_swap shape hk positive ht normal ((flagBranch_iff_card_lt shape hk positive ht).mpr drop)

end ThreePlane.Bridge
