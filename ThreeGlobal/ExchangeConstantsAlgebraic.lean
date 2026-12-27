module

public import ThreeGlobal.ExchangeConstantsRanks
public import ThreeGlobal.ProfileArithmetic

/-!
# The rank test over arbitrary characteristic-zero constants

Use one extension of the generic coordinates for the intersection
tables. An independent identification over algebraic extensions
provides the reverse inclusion of the finite images.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- All solutions and their labeled ranks under scalar extension. -/
theorem extend_flag_ranks (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
    (s : Shape a n m) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m),
      SameRanks Subtype.val Subtype.val e ∧
      ∀ P Q, Profile.profile (e P) (e Q) = Profile.profile P Q := by
  obtain ⟨f,onto,prof,_,u,transport⟩ := Blocks.extend_solutions K L s
  have inj : Function.Injective f := by
    intro P Q eq
    have same : Profile.profile P P = Profile.profile P Q := by
      rw [← prof P P,← prof P Q,eq]
    obtain ⟨_,a,b⟩ := (Profile.orbit_iff s P P P Q).mpr same
    exact a.symm.trans b
  have := (geometric_cell_finite K s).1
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,SameRanks.of_fieldImage u transport,prof⟩

/-- Compare with an algebraically closed algebraic extension first.
The inverse relabeling for the order bound can be chosen separately. -/
theorem closed_flag_comparison (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L] (s : Shape a n m) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m),
      SameAction (geometricAction K n m a) (geometricAction L n m a) e ∧
      SameRanks Subtype.val Subtype.val e := by
  obtain ⟨e,ranks,_⟩ := extend_flag_ranks K L s
  obtain ⟨ψ,d,_,move,_⟩ := Profile.algebraic_comparison K L n m a
  have := (geometric_cell_finite L s).1
  refine ⟨e,SameAction.of_inclusions e d ?_ (fun u => ⟨ψ u,move u⟩),ranks⟩
  intro g
  have small : RankTest Subtype.val (geometricAction K n m a g) :=
    (all_of_conjugate g (fun _ => rfl)).small
  obtain ⟨u,hu⟩ := (flag_rank_table s _).1.mpr ((ranks.test _).mpr small)
  exact ⟨u,fun x => by simp [hu]⟩

variable {K : Type} [Field K] [CharZero K] (s : Shape a n m)

include s in
theorem arithmetic_flag_rank_table (σ : Perm ↥(solutions (geometricCell K ι n) a m)) :
    ((∃ g, geometricAction K n m a g = σ) ↔ RankTest Subtype.val σ) ∧
    ((∃ g, geometricAction K n m a g = σ) ↔ AllIntersections Subtype.val σ) := by
  obtain ⟨e,h,ranks⟩ := closed_flag_comparison K (AlgebraicClosure K) s
  have small := (image_congr_iff h σ).trans
    ((flag_rank_table s _).1.trans (ranks.test σ))
  refine ⟨small,?_,fun a => small.mpr a.small⟩
  rintro ⟨g,rfl⟩
  exact all_of_conjugate g fun _ => rfl

end ThreePlane.Exchange
