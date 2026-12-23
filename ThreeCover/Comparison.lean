module

public import ThreeCover.GenericAction
public import ThreeCover.Front
public import ThreeCover.Lengths
public import ThreeCover.OneDouble

/-!
Two comparisons to a finite affine cover. The affine one uses the
unreduced ring of any graph chart through the critical plane, provided
the chart models the whole special fiber. The product one uses the
local rings at all solutions. Neither assumes an inertia computation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Affine Cover Module MvPolynomial
open scoped TensorProduct

variable {K L E₀ ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field E₀] [Fintype ι]
variable {n k m : ℕ} {a : ι → Fin k → ℕ}
  {g : ι → Frame L (Fin n)} {g₀ : ι → Frame E₀ (Fin n)}
  {H : Submodule L (Fin n → L)}

section Comparison

variable [IsAlgClosed L]

theorem Solution.chart_count (h : Solution g a m H) (r : Retraction H)
    (p : Shape a n m) (w : Positive E₀ a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m)) :
    Nat.card (Solution.ringAt r g a m →ₐ[L] L) + 1 = finrank L (Solution.ringAt r g a m) := by
  obtain ⟨f,hf,hn,hs,hno⟩ := h.center_obstructed r p w d hk c
  exact oneDouble_card_add_one_eq_finrank hf hn hs hno (h.unique_tangent_point r p w d hk c)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra R L]

theorem Solution.chart_comparison (h : Solution g a m H) (r : Retraction H)
    (p : Shape a n m) (w : Positive E₀ a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m))
    (e : (L ⊗[R] S) ≃ₐ[L] Solution.ringAt r g a m) :
    Nat.card (S →ₐ[R] L) + 1 = finrank L (L ⊗[R] S) := by
  obtain ⟨f,hf,hn,hs,hno⟩ := h.center_obstructed r p w d hk c
  exact oneDouble_fiber_card_add_one_eq_finrank e hf hn hs hno
    (h.unique_tangent_point r p w d hk c)

end Comparison

/-- All-local formulation. The product has one factor for each actual
solution plane, with the local ring of its own centered graph chart. -/
abbrev localFactors (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ) :=
  (P : ↥(solutions g a m)) → Solution.fiberRing (show Solution g a m P.val from P.property)

theorem Solution.local_comparison {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra R L] (h : Solution g a m H)
    (p : Shape a n m) (w : Positive E₀ a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (c : Critical H (steps g a m))
    (e : (L ⊗[R] S) ≃ₐ[L] localFactors g a m) :
    Nat.card (S →ₐ[R] L) + 1 = finrank L (L ⊗[R] S) := by
  let := (solutions_finite p w d hk).fintype
  obtain ⟨hd,hr⟩ := divisor_fiber p w d hk h c
  exact card_add_one_eq_finrank (P := fun P : ↥(solutions g a m) =>
    Solution.fiberRing (show Solution g a m P.val from P.property))
    (i₀ := ⟨H,h⟩) e hd (fun P hP =>
      (hr P.val P.property (fun he => hP (Subtype.ext he))).2)

variable (R S F E : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Module.Free R S]
  [CharZero F] [IsFractionRing R F] [IsAlgClosure F E]
  [Algebra R L] [IsAlgClosed L] [CharZero L] [Algebra K E₀]

/-- The comparison is sufficient whether it is made separately in each
local ring or with one chart containing the whole geometric fiber. -/
theorem conditional_monodromy (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀)) (h₀ : ∃ H, Solution g₀ a m H)
    (ht : (aeval (R := K) (flagEntries g)).ker.height = 1)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m))
    (model : Nonempty ((L ⊗[R] S) ≃ₐ[L] localFactors g a m) ∨
      ∃ r : Retraction H, Nonempty ((L ⊗[R] S) ≃ₐ[L] Solution.ringAt r g a m)) :
    HasSwap (genericAction R S F E) ∧
      (Twice (genericAction R S F E) → Function.Surjective (genericAction R S F E)) := by
  have w := positive_of_independent hi h₀
  have d := divisorial_of_height_one ht
  have length : Nat.card (S →ₐ[R] L) + 1 = finrank L (L ⊗[R] S) := by
    rcases model with ⟨e⟩ | ⟨r,⟨e⟩⟩
    · exact h.local_comparison p w d hk c e.some
    · exact h.chart_comparison r p w d hk c e
  obtain ⟨s, hf⟩ := swap_of_length R S F E L length
  exact ⟨s, fun dt => Cover.symmetric _ dt s⟩

end ThreePlane.Frame
