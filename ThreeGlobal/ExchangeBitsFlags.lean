module

public import ThreeGlobal.ExchangeBitsDetect

/-!
# Sharp rank tests for actual solutions and generic incidence lifts
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

open Module

variable {E : Type} [Field E] {n : ℕ} (V : Ω → Submodule E (Fin n → E))

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))

theorem decoded_test_count (h : decodeCounts (flagCounts s P) = some xs) :
    (SharpTests flagPlane (geometricAction K n m a) (mirrorCount xs) ∧
      SharpTree flagPlane (geometricAction K n m a) (mirrorCount xs)) ∧
    (SharpTests incidentPlane (incidenceAction K n m a) (mirrorCount xs) ∧
      SharpTree incidentPlane (incidenceAction K n m a) (mirrorCount xs)) :=
  ⟨((decode_flags s P xs).mp h).optimal _ (flag_pair_closure s K) (flag_rank_table s),
    ((decode_incidence s P xs).mp h).optimal _ (incidence_pair_closure s K)
      (incidence_rank_table s)⟩

end ThreePlane.Exchange.Wreath
