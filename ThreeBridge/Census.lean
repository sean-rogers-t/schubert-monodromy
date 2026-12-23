module

public import ThreeBridge.CensusOrdinary
public import ThreeBridge.CensusLength
public import ThreeBridge.Parameter

/-!
# Exact specialization count for an integral Schubert incidence

Use the entire algebra of the special fiber even when there is no
specified solution. Integrality and surjectivity give a finite free
model over the trait. Normality of the source is unnecessary here.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame
open AlgebraicGeometry CategoryTheory ThreePlane.Trait Cover LocalLength
open scoped Classical TensorProduct

variable {R L ι : Type} [CommRing R] [Field L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {y : Spec ↧L ⟶ Spec ↧R}

section Fiber

variable {B : Type} [CommRing B] [Algebra L B] (T : FiberAlgebra M m y B)

include T in
/-- With no branching, every infinitesimal lift is constant. -/
theorem FiberAlgebra.no_first (hb : ¬ Branch (projection M m) y) :
    ∀ π : B →ₐ[L] L, ∀ f, First π f → f = 0 := by
  intro π f hf
  have hi := not_not.mp hb
  have he : hf.jet = (TrivSqZeroExt.inlAlgHom L L L).comp π := by
    apply (T.lifts (DualNumber L)).injective
    apply hi
    rw [← T.naturality, ← T.naturality]
    exact congrArg (T.lifts L) (AlgHom.ext fun _ => rfl)
  exact LinearMap.ext fun x => congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he x)

variable [IsAlgClosed L]

/-- Each geometric point of the fiber algebra represents one unmarked plane. -/
def FiberAlgebra.planes (hs : AtFlags M y g a m) (hn : n = k + m) :
    (B →ₐ[L] L) ≃ ↥(solutions g a m) :=
  (T.lifts L).trans ((allLifts hs hn L).trans (planesAtField g a m))

variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀] [Fintype ι]

include T in
theorem fiber_census [Algebra.FiniteType L B]
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M y g a m) :
    finrank L B = Nat.card ↥(solutions g a m) + if Branch (projection M m) y then 1 else 0 := by
  rw [← Nat.card_congr (T.planes hs shape.size)]
  by_cases hb : Branch (projection M m) y
  · rw [ite_eq_left hb]
    obtain ⟨H,h,c⟩ := (branch_iff hs shape d (solutions_finite shape w d hk)).mp hb
    exact (special_count hs shape w d hk T h c).symm
  rw [ite_eq_right hb, add_zero]
  exact (ordinary_card_eq_finrank (T.no_first hb)).symm

end Fiber

open CategoryTheory.Limits in
/-- Surjectivity alone supplies a solution at every algebraically closed
test field. The pullback is a nonempty Jacobson scheme. -/
theorem solutions_nonempty_of_surjective [IsAlgClosed L] [Surjective (projection M m)]
    (hs : AtFlags M y g a m) (hn : n = k + m) : Nonempty ↥(solutions g a m) := by
  let f := projection M m
  obtain ⟨z, _⟩ := (pullback.snd f y).surjective (IsLocalRing.closedPoint L)
  have : JacobsonSpace ↥(pullback f y) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f y)
  obtain ⟨w, _, hw⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨z, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  exact ⟨fieldLifts hs hn ((geometricLifts f y).symm ⟨w, hw⟩)⟩

variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [IsAlgClosed L] [Fintype ι] {b : Spec ↧R} [Algebra (Ring b) L]
    [IsLocalHom (algebraMap (Ring b) L)] [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
    {E F : Type} [Field F] [Field E] [Algebra (Ring b) F] [Algebra (Ring b) E]
    [Algebra F E] [IsScalarTower (Ring b) F E] [IsAlgClosed E] [CharZero F]
    [IsFractionRing (Ring b) F] [IsAlgClosure F E]
    {g₀ : ι → Frame E (Fin n)}

/-- Both the generic count and the special length come from the same
finite algebra. The inequality needs no source condition. Either global
integrality or a single family covering the stalks gives equality. -/
structure FiberComparison (generic special : ℕ) (branch domain : Prop) : Prop where
  pos : 0 < generic
  le : generic ≤ special + if branch then 1 else 0
  eq : domain → generic = special + if branch then 1 else 0

include F in
theorem family_comparison [Surjective (projection M m)]
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (point b L) g a m) (hg : AtFlags M (point b E) g₀ a m) :
    FiberComparison (Nat.card ↥(solutions g₀ a m)) (Nat.card ↥(solutions g a m))
      (Branch (projection M m) (point b L))
      (IsIntegral (family M m) ∨ Parametrized (projection M m) b) := by
  have hf := isFinite_stalk_of_finite_lifts (projection M m) b (L := L)
    (finiteLifts hs shape w d hk)
  obtain ⟨S, _, _, fin, ⟨C⟩⟩ := Trait.affine (projection M m) b
  have count := fiber_census (specialAlgebra C L) shape w d hk hs
  let e := genericPlanes C hg shape.size
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.card_pos_iff.mpr ⟨solutions_nonempty_of_surjective hg shape.size, ?_⟩
    exact ((AlgHom.liftEquiv (Ring b) E S E).symm.trans e).finite_iff.mp inferInstance
  · rw [← count, ← Nat.card_congr e, Nat.card_congr (AlgHom.liftEquiv (Ring b) E S E)]
    exact (card_algHom_le_finrank E _ E).trans (field_length_le_special (Ring b) S L E)
  intro hd
  have dom : IsDomain S := by
    rcases hd with h | ⟨D, _, _, _, j, r, over, fac⟩
    · exact C.domain
    · exact (C.normal_of_family j r over fac).1
  have faith := C.faithful
  have : Module.IsTorsionFree (Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  have free : Module.Free (Ring b) S := Module.free_of_finite_type_torsion_free'
  rw [← Nat.card_congr e, Schubert.Inertia.card (Ring b) S F E, ← count, finrank_baseChange]

include F in
/-- On the full family, every branch contributes exactly one lost point.
No normality or chosen special point is assumed. -/
theorem family_census [IsIntegral (family M m)] [Surjective (projection M m)]
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (point b L) g a m) (hg : AtFlags M (point b E) g₀ a m) :
    Nat.card ↥(solutions g₀ a m) = Nat.card ↥(solutions g a m) +
      if Branch (projection M m) (point b L) then 1 else 0 :=
  (family_comparison (F := F) shape w d hk hs hg).eq (Or.inl inferInstance)

end ThreePlane.Bridge
