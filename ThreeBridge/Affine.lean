module

public import ThreeBridge.Passage
public import ThreeBridge.AffinePoint
public import ThreeBridge.Positive

/-!
# The actual affine base and its divisorial specialization

Adapted from the separate affine-point consumer test. Surjectivity
here follows from one geometric generic solution.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open AlgebraicGeometry CategoryTheory ThreePlane.Trait ThreePlane.Cover

variable {R L ι : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {H : Submodule L (Fin n → L)}
    {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [Fintype ι] [CharZero L] {E F : Type} [Field F] [Field E] [Algebra R F]
    [Algebra R E] [Algebra F E] [IsScalarTower R F E] [IsAlgClosed E] [CharZero F]
    [IsFractionRing R F] [IsAlgClosure F E] {g₀ : ι → Frame E (Fin n)}

theorem affine_swap [IsIntegral (family M m)]
    (y : R →+* L) (ht : (RingHom.ker y).height = 1)
    (normal : ∀ x : family M m, projection M m x = affine_prime y →
      IsIntegrallyClosed ((family M m).presheaf.stalk x))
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
  apply family_swap (b := b) (by rw [hb]; exact normal) shape w d hk _ _ fixed h c
  · rw [hs']; exact hs
  · rw [hg']; exact hg

end ThreePlane.Bridge
