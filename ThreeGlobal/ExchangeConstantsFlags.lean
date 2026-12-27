module

public import ThreeGlobal.ExchangeConstantsAlgebraic

/-!
# The action for one fixed shape across characteristic-zero fields

The initial data are identical partitions and independent flags.
Compare both fields with the rational field, using one relabeling
for every subset of the solution set.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] (s : Shape a n m)

include s in
theorem SameRanks.flag_action
    {e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m)}
    (h : SameRanks Subtype.val Subtype.val e) :
    SameAction (geometricAction K n m a) (geometricAction L n m a) e := by
  apply SameAction.of_image_iff
  intro p
  rw [(arithmetic_flag_rank_table s _).1,(arithmetic_flag_rank_table s _).1,h.test]

/-- For an extension, including a transcendental one, the identification
given by extension of the solutions also matches the permutation images. -/
theorem flag_extension (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] (s : Shape a n m) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m),
      SameAction (geometricAction K n m a) (geometricAction L n m a) e ∧
      SameRanks Subtype.val Subtype.val e ∧
      ∀ P Q, Profile.profile (e P) (e Q) = Profile.profile P Q := by
  obtain ⟨e,h,p⟩ := extend_flag_ranks K L s
  exact ⟨e,h.flag_action s,h,p⟩

/-- No embedding between the two constant fields is required. -/
theorem flag_constants_profile (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    (s : Shape a n m) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m),
      SameAction (geometricAction K n m a) (geometricAction L n m a) e ∧
      SameRanks Subtype.val Subtype.val e ∧
      ∀ P Q, Profile.profile (e P) (e Q) = Profile.profile P Q := by
  obtain ⟨u,hu,ru,pu⟩ := flag_extension ℚ K s
  obtain ⟨v,hv,rv,pv⟩ := flag_extension ℚ L s
  refine ⟨u.symm.trans v,hu.symm.trans hv,ru.symm.trans rv,fun P Q => ?_⟩
  rw [Equiv.trans_apply,Equiv.trans_apply,pv,← pu (u.symm P) (u.symm Q),
    u.apply_symm_apply,u.apply_symm_apply]

theorem flag_constants (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    (s : Shape a n m) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m),
      SameAction (geometricAction K n m a) (geometricAction L n m a) e ∧
      SameRanks Subtype.val Subtype.val e := by
  obtain ⟨e,h,r,_⟩ := flag_constants_profile K L s
  exact ⟨e,h,r⟩

end ThreePlane.Exchange
