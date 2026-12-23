module

public import ThreeCover.Correspondence
public import ThreeCover.Artin

/-!
# The total length of a common chart

In rank at most three at a critical solution over a divisorial frame,
a single chart can contain the whole finite solution set. Its dimension
over the algebraically closed coefficient field is the number of solutions
plus one. Comparison with the product of the individually centered local
rings is an abstract algebra isomorphism, with choices at the double point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame.Solution

open Affine Cover Module

variable {K L F ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Field F] [Fintype ι] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
    {H : Submodule L (Fin n → L)}

/-- Each field-valued solution contributes one to the length of any
common chart, with one additional dimension at the critical point. -/
theorem common_count (h : Solution g a m H) (B : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker B.p))
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m)) :
    finrank L (ringAt B g a m) = Nat.card ↥(solutions g a m) + 1 := by
  rw [← Nat.card_congr (h.pointsEquiv B hl)]
  exact (h.chart_count B p w d hk c).symm

/-- Such a common chart exists, since finiteness of the solution set
follows from the divisorial hypotheses in these ranks. -/
theorem exists_common_count (h : Solution g a m H)
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m)) :
    ∃ B : Retraction H, (∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker B.p)) ∧
      finrank L (ringAt B g a m) = Nat.card ↥(solutions g a m) + 1 := by
  obtain ⟨B, hl⟩ := h.common_retraction_of_finite (solutions_finite p w d hk)
  exact ⟨B, hl, h.common_count B hl p w d hk c⟩

/-- Compare the first neighborhoods indexed by chart points to their
corresponding local factors. The matching at the critical point uses
a choice of identifications of both algebras with the dual numbers. -/
theorem common_equiv_localFactors (h : Solution g a m H) (B : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker B.p))
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m)) :
    Nonempty (ringAt B g a m ≃ₐ[L] localFactors g a m) := by
  classical
  obtain ⟨f, hf, hn, hs, hno⟩ := h.center_obstructed B p w d hk c
  have hz := h.unique_tangent_point B p w d hk c
  obtain ⟨hd, hr⟩ := divisor_fiber p w d hk h c
  let i := h.pointsEquiv B hl
  have hi : i (h.pointAt B) = ⟨H, h⟩ := h.pointsEquiv_pointAt B hl
  have l (π : ringAt B g a m →ₐ[L] L) :
      Nonempty (firstNeighborhood π ≃ₐ[L] atSolution (i π)) := by
    by_cases he : π = h.pointAt B
    · subst π
      rw [hi]
      exact ⟨(doubleNeighborhood hf hn hs).trans hd.some.symm⟩
    · have hp : (i π).val ≠ H := by
        intro heq
        exact he (i.injective ((Subtype.ext heq).trans hi.symm))
      obtain ⟨_, ⟨e⟩⟩ := hr (i π).val (i π).property hp
      exact ⟨(ordinaryNeighborhood (hz π he)).trans e.symm⟩
  exact ⟨(oneDoubleEquiv hf hn hs hno hz).trans
    ((AlgEquiv.piCongrRight fun π ↦ (l π).some).trans
      (AlgEquiv.piCongrLeft L atSolution i))⟩

end ThreePlane.Frame.Solution
