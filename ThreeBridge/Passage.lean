module

public import ThreeBridge.Count
public import ThreeBridge.ClosedAffine
public import ThreeBridge.RowsUniversal
public import ThreeFlags.Divisor

/-!
# From the actual closed incidence to the field action

The base has a divisorial point with DVR local ring. The argument builds
its entire finite model from properness, the Schubert equations and the
geometric fiber. It needs integrality and local normality of the source.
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

variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
  [Fintype ι] {b : Spec ↧R} [Algebra (Ring b) L] [IsLocalHom (algebraMap (Ring b) L)]
  [CharZero L] [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
  {E F : Type} [Field F] [Field E] [Algebra (Ring b) F] [Algebra (Ring b) E]
  [Algebra F E] [IsScalarTower (Ring b) F E] [IsAlgClosed E] [CharZero F]
  [IsFractionRing (Ring b) F] [IsAlgClosure F E]
  {g₀ : ι → Frame E (Fin n)}

/-- Local-to-global passage. No model, algebra presentation, common graph,
local lengths, or equivariance data occur among the hypotheses. -/
theorem family_swap [IsIntegral (family M m)] [Surjective (projection M m)]
    (normal : ∀ x : family M m, projection M m x = b →
      IsIntegrallyClosed ((family M m).presheaf.stalk x))
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (point b L) g a m)
    (hg : AtFlags M (point b E) g₀ a m) (fixed : FixedEntries F g₀)
    (h : Solution g a m H) (c : Critical H (steps g a m)) :
    HasSwap (solutionAction a m fixed) ∧
      (Twice (solutionAction a m fixed) → Function.Surjective (solutionAction a m fixed)) := by
  have hf := isFinite_stalk_of_finite_lifts (projection M m) b (L := L)
    (finiteLifts hs shape w d hk)
  obtain ⟨S, _, _, fin, free, faith, dom, ns, ⟨C⟩⟩ :=
    finite_normal_chart_local (projection M m) b normal
  exact action_from_chart shape w d hk C hs hg fixed h c

variable [IsDomain R] [Algebra R E]

omit [Fintype ι] in
theorem projection_surjective
    (inj : Function.Injective (algebraMap R E)) (hn : n = k + m)
    (hg : AtFlags M (Spec.map (CommRingCat.ofHom (algebraMap R E))) g₀ a m)
    (hp : ∃ P, Solution g₀ a m P) : Surjective (projection M m) := by
  obtain ⟨P,hP⟩ := hp
  let x := (fieldLifts hg hn).symm ⟨P,hP⟩
  exact Closed.surjective_of_lift (compatible M) m inj x

end ThreePlane.Bridge
