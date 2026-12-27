module

public import ThreeGlobal.ExchangeConstantsFlags

/-!
# Arithmetic monodromy on the generic incidence points

The point equivalences commute with the map to their actual planes.
All flags are generic over the indicated constants.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] (s : Shape a n m)

/-- The underlying solution plane of a geometric point of the generic fiber. -/
abbrev incidencePlane
    (P : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :=
  underlying (universalRows K n a m) m P.val

theorem incidence_flag_ranks (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    let e := fieldLifts (generic_rows K n m a) s.size
    SameAction (incidenceAction K n m a) (geometricAction K n m a) e ∧
      SameRanks incidencePlane Subtype.val e := by
  intro e
  exact ⟨SameAction.of_equivariant (incidence_equivariant K a s.size),
    SameRanks.of_eq fun X => fieldLifts_apply _ _ X⟩

include s in
theorem arithmetic_incidence_rank_table
    (σ : Perm (GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)))) :
    ((∃ g, incidenceAction K n m a g = σ) ↔ RankTest incidencePlane σ) ∧
    ((∃ g, incidenceAction K n m a g = σ) ↔ AllIntersections incidencePlane σ) := by
  obtain ⟨h,ranks⟩ := incidence_flag_ranks K s
  have small := (image_congr_iff h σ).trans
    ((arithmetic_flag_rank_table s _).1.trans (ranks.test σ))
  refine ⟨small,?_,fun a => small.mpr a.small⟩
  rintro ⟨g,rfl⟩
  refine all_of_conjugate g fun X => ?_
  let e := fieldLifts (generic_rows K n m a) s.size
  have eq (Z) : (e Z).val = incidencePlane Z := fieldLifts_apply _ _ Z
  rw [← eq,← eq]
  exact congrArg Subtype.val (incidence_equivariant K a s.size g X)

include s in
theorem incidence_constants_of_flags
    {e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m)}
    (r : SameRanks Subtype.val Subtype.val e) :
    let d := (fieldLifts (generic_rows K n m a) s.size).trans
      (e.trans (fieldLifts (generic_rows L n m a) s.size).symm)
    SameAction (incidenceAction K n m a) (incidenceAction L n m a) d ∧
      SameRanks incidencePlane incidencePlane d := by
  obtain ⟨u,ru⟩ := incidence_flag_ranks K s
  obtain ⟨v,rv⟩ := incidence_flag_ranks L s
  exact ⟨u.trans ((r.flag_action s).trans v.symm),ru.trans (r.trans rv.symm)⟩

theorem incidence_constants (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    (s : Shape a n m) :
    ∃ e : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) ≃
        GeoPoints (schubertMap L n m a) (AlgebraicClosure (CellField L ι n)),
      SameAction (incidenceAction K n m a) (incidenceAction L n m a) e ∧
      SameRanks incidencePlane incidencePlane e := by
  obtain ⟨_,_,r⟩ := flag_constants K L s
  exact ⟨_,incidence_constants_of_flags s r⟩

end ThreePlane.Exchange
