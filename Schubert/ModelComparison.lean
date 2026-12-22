module

public import Schubert.ModelOpen
public import Schubert.LocalFiber
public import Schubert.FiniteDescent

@[expose] public section

/-! # The marked finite open, the unmarked fibers, and the divisor proof

No finiteness of the frame chart is assumed. The only geometric
finiteness test below is membership in the maximal finite open of the
scheme map. Model is explicit in all the scheme statements.
-/

noncomputable section
namespace Schubert.Global.Model
open AlgebraicGeometry CategoryTheory Module FrameMap FrameInputs Intrinsic Augmented MvPolynomial

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ}
  (D : Model α β c) {K : Type u} [Field K]

section Comparison
variable [Finite ι]

/-- The geometric unmarked criterion for the maximal finite open. -/
theorem finite_iff_lines (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c) :
    ((D.target ↧K).symm B) (IsLocalRing.closedPoint K) ∈ D.finiteLocus ↔
      let P := underlying (mapInputs (algebraMap K (AlgebraicClosure K)) B)
      Finite (Solutions (Fintype.card α) P) ∧
      ∀ H : Solutions (Fintype.card α) P, ∀ i,
        finrank (AlgebraicClosure K) (H.val ⊓ P i : Submodule _ _) = 1 := by
  rw [D.finite_inputs_iff]
  exact finite_fiber_iff _ dim

variable [Infinite K]

/-- At every field point of the finite open, the marked lifts are in
bijection with the solutions, even over a nonclosed infinite field. -/
def unmarked (dim : 0 < Fintype.card α + Fintype.card β) (y : Spec ↧K ⟶ D.Y)
    (hy : y (IsLocalRing.closedPoint K) ∈ D.finiteLocus) :
    {x : Spec ↧K ⟶ D.X // x ≫ D.proj = y} ≃
      Solutions (Fintype.card α) (underlying (D.target _ y)) :=
  (D.liftsEquiv y).trans (finiteForget _ dim (((D.finite_iff y).mp hy).rational _))

/-- The marked lifts of an entire family of inputs are equivalent to
the unmarked solutions over the test algebra. Finiteness is tested on
the residue point alone. -/
def unmarkedLocal {R : Type u} [CommRing R] [Algebra K R]
    (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (dim : 0 < Fintype.card α + Fintype.card β) (y : Spec ↧R ⟶ D.Y)
    (hy : (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ y) (IsLocalRing.closedPoint K)
      ∈ D.finiteLocus) :
    {x : Spec ↧R ⟶ D.X // x ≫ D.proj = y} ≃ UnmarkedFiber (D.target _ y) := by
  have fin := (D.finite_iff _).mp hy
  rw [D.target_nat] at fin
  exact (D.liftsEquiv y).trans (localForget ρ _ hρ dim (fin.rational _))

end Comparison

variable [Fintype ι] {a : ι → ℕ} {k : Type*} [Field k] [Algebra k K]
  [CharZero K] [DecidableEq ι] [DecidableEq β]

abbrev inputRanks (α β : Type*) [Fintype α] [Fintype β] {ι : Type*}
    (a : ι → ℕ) (i : ι) :=
  Fintype.card α + Fintype.card β - (1 + (Fintype.card β - a i))

/-- Apply the earlier divisor proof using just the global finite-open
condition in place of the two auxiliary finiteness and rank hypotheses. -/
theorem survives (M : Model α β (inputRanks α β a)) (z : SFrame K α β a)
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (e : (ι × β) ≃ Out α β ι a) (dim : 0 < Fintype.card α + Fintype.card β)
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (prime : Derivative.GenericDivisor k (entries z))
    (critical : aeval (entries z) (jacobian k (Extra α β a) e) = 0)
    (hy : ((M.target ↧K).symm (inputPoints (forget z) inj))
      (IsLocalRing.closedPoint K) ∈ M.finiteLocus) :
    Survives k e z :=
  survives_of_geometric z inj e dim pos sizes total prime critical
    ((M.finite_inputs_iff _).mp hy)

end Schubert.Global.Model
