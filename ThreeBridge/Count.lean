module

public import ThreeBridge.Model
public import ThreeBridge.Action
public import ThreeBridge.Finiteness
public import ThreeBridge.LocalTrait

/-!
# Applying the local ramification result to the whole family

The hypotheses in these lemmas describe the closed incidence, the flag
data and a critical point. In particular there are no assumptions about
the length, a comparison of local rings or the degree of the cover.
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

variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [Fintype ι] (hy : AtFlags M y g a m) (shape : Shape a n m)
    (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)

include hy shape w d hk in
theorem finiteLifts : Finite (Above (projection M m) y) :=
  (fieldLifts hy shape.size).finite_iff.mpr (solutions_finite shape w d hk).to_subtype

include hy shape w d hk in
theorem special_count {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    (T : FiberAlgebra M m y B) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    Nat.card (B →ₐ[L] L) + 1 = finrank L B := by
  obtain ⟨p, hp⟩ := h.common_retraction_of_finite (solutions_finite shape w d hk)
  let e := fullAlgebra hy shape.size h p hp T
  have he := Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl (R := L) (A₁ := L)))
  rw [← he, ← e.toLinearEquiv.finrank_eq]
  exact h.chart_count p shape w d hk c

variable {S : Type} [CommRing S] {b : Spec ↧R} [Algebra (Ring b) S]
  {E F : Type} [Field F] [Field E] [Algebra (Ring b) F] [Algebra (Ring b) E]
  [Algebra F E] [IsScalarTower (Ring b) F E] [IsAlgClosed E]
  {g₀ : ι → Frame E (Fin n)}
  (C : Chart (projection M m) b S)

def genericPlanes (C : Chart (projection M m) b S)
    (hg : AtFlags M (point b E) g₀ a m) (hn : n = k + m) :
    (S →ₐ[Ring b] E) ≃ ↥(solutions g₀ a m) :=
  (C.lifts E).trans (fieldLifts hg hn)

omit [Fintype ι] in
theorem genericPlanes_natural (hg : AtFlags M (point b E) g₀ a m) (hn : n = k + m) :
    NaturalPlanes F (genericPlanes C hg hn) := by
  intro φ x v hv
  have he : (genericPlanes C hg hn ((φ.restrictScalars (Ring b)).comp x)).val =
      Submodule.span E ((fun z : Fin n → E => φ ∘ z) ''
        ((genericPlanes C hg hn x).val : Set (Fin n → E))) := by
    change underlying M m (C.lifts E _).val = _
    rw [C.lifts_natural]
    exact underlying_map M m φ.toRingHom (C.lifts E x).val
  rw [he]
  exact Submodule.subset_span ⟨v,hv,rfl⟩

variable [Algebra (Ring b) L] [CharZero L] [CharZero F]
  [IsDomain (Ring b)] [IsIntegrallyClosed (Ring b)] [IsFractionRing (Ring b) F]
  [IsAlgClosure F E]

include C shape w d hk in
theorem action_from_chart [IsDomain S] [Module.Finite (Ring b) S] [FaithfulSMul (Ring b) S]
    [IsIntegrallyClosed S] [Module.Free (Ring b) S]
    (hs : AtFlags M (point b L) g a m)
    (hg : AtFlags M (point b E) g₀ a m) (fixed : FixedEntries F g₀)
    (h : Solution g a m H) (c : Critical H (steps g a m)) :
    HasSwap (solutionAction a m fixed) ∧
      (Twice (solutionAction a m fixed) → Function.Surjective (solutionAction a m fixed)) := by
  have count : Nat.card (S →ₐ[Ring b] L) + 1 = finrank L (L ⊗[Ring b] S) := by
    rw [Nat.card_congr (AlgHom.liftEquiv (Ring b) L S L)]
    exact special_count hs shape w d hk (specialAlgebra C L) h c
  obtain ⟨s,hfin⟩ := swap_of_length (Ring b) S F E L count
  exact solution_action_of_natural fixed (genericPlanes C hg shape.size)
    (genericPlanes_natural C hg shape.size) s (fun dt => Cover.symmetric _ dt s)

end ThreePlane.Bridge
