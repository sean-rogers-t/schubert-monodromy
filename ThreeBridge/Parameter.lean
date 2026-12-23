module

public import ThreeBridge.Branch
public import ThreeBridge.FactorClosed

/-!
# A single normal parameter space in lieu of global source assumptions

It suffices to parametrize the local tests through one normal affine
domain. No integrality or normality of the Schubert scheme itself is
assumed in this version.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open AlgebraicGeometry CategoryTheory ThreePlane.Trait
variable {R L ι : Type} [CommRing R] [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {y : Spec ↧L ⟶ Spec ↧R}
    {H : Submodule L (Fin n → L)}

open Cover
open scoped TensorProduct

/-- A single family over the trait reaches the whole local scheme at each
point above b. This is a test on local rings, not on residue fields. -/
def Parametrized {X Y : Scheme.{0}} (f : X ⟶ Y) (b : Y) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D)
    (j : Spec ↧D ⟶ X) (r : Spec ↧D ⟶ Spec (Y.presheaf.stalk b)),
    j ≫ f = r ≫ Y.fromSpecStalk b ∧
      ∀ x : X, f x = b → ∃ l : Spec (X.presheaf.stalk x) ⟶ Spec ↧D,
        l ≫ j = X.fromSpecStalk x

section
variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
  [Fintype ι] {b : Spec ↧R} [Algebra (Ring b) L] [IsLocalHom (algebraMap (Ring b) L)]
  [CharZero L] [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
  {E F : Type} [Field F] [Field E] [Algebra (Ring b) F] [Algebra (Ring b) E]
  [Algebra F E] [IsScalarTower (Ring b) F E] [IsAlgClosed E] [CharZero F]
  [IsFractionRing (Ring b) F] [IsAlgClosure F E]
  {g₀ : ι → Frame E (Fin n)}

theorem param_swap [Surjective (projection M m)]
    (param : Parametrized (projection M m) b)
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (point b L) g a m)
    (hg : AtFlags M (point b E) g₀ a m) (fixed : FixedEntries F g₀)
    (h : Solution g a m H) (c : Critical H (steps g a m)) :
    HasSwap (solutionAction a m fixed) ∧
      (Twice (solutionAction a m fixed) → Function.Surjective (solutionAction a m fixed)) := by
  have hf := isFinite_stalk_of_finite_lifts (projection M m) b (L := L)
    (finiteLifts hs shape w d hk)
  obtain ⟨D, _, _, _, j, r, over, fac⟩ := param
  obtain ⟨S, _, _, fin, free, faith, dom, ns, ⟨C⟩⟩ :=
    finite_normal_chart_of_family (projection M m) b j r over fac
  exact action_from_chart shape w d hk C hs hg fixed h c

end

section
variable {R L ι : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {H : Submodule L (Fin n → L)}
    {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [Fintype ι] [CharZero L] {E F : Type} [Field F] [Field E] [Algebra R F]
    [Algebra R E] [Algebra F E] [IsScalarTower R F E] [IsAlgClosed E] [CharZero F]
    [IsFractionRing R F] [IsAlgClosure F E] {g₀ : ι → Frame E (Fin n)}

theorem affine_param_swap
    (y : R →+* L) (ht : (RingHom.ker y).height = 1)
    (param : Parametrized (projection M m) (affine_prime y))
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (Spec.map (CommRingCat.ofHom y)) g a m)
    (hg : AtFlags M (Spec.map (CommRingCat.ofHom (algebraMap R E))) g₀ a m)
    (fixed : FixedEntries F g₀) (hp : ∃ P, Solution g₀ a m P) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    HasSwap (solutionAction a m fixed) ∧
      (Twice (solutionAction a m fixed) → Function.Surjective (solutionAction a m fixed)) := by
  have inj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  have surj := projection_surjective inj shape.size hg hp
  obtain ⟨b, _, _, _, _, _, hloc, hfrac, htow, hs', hg'⟩ := affine_point F E y ht
  have hb : b = affine_prime y := (point_closed b L).symm.trans
    (congrArg (fun v : Spec ↧L ⟶ Spec ↧R ↦ v (IsLocalRing.closedPoint L)) hs')
  apply param_swap (b := b) (by rw [hb]; exact param) shape w d hk _ _ fixed h c
  · rw [hs']; exact hs
  · rw [hg']; exact hg

end

open MvPolynomial

section
variable {K : Type} [Field K] [Algebra K L] [CharZero K] [Fintype ι]
    {x : ↥(strictIndices ι n) → L}

omit [IsAlgClosed L] in
theorem parameter_branch_swap
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)
    (param : Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom))
    (hb : FlagBranch K a m x) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) := by
  obtain ⟨H,h,c⟩ := (flagBranch_iff shape hk positive ht).mp hb
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have hs := atFlags_change he (special_rows K x a m)
  rw [he] at c
  exact affine_param_swap (specialMap K x) (by rw [special_ker, ht])
    (by rw [special_prime]; exact param) shape (positive_geometric shape positive) d hk
    hs (generic_rows K n m a) (fixedEntries_geometricCell K ι n) positive
    ((solution_change he).mp h) c

end

end ThreePlane.Bridge
