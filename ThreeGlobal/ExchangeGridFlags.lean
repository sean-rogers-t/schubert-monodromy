module

public import ThreeGlobal.ExchangeGridTransfer
public import ThreeGlobal.ExchangeGridProof

/-!
# Recovery as a subgroup of permutations on the given solutions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t d : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

variable {X Y Z V W : Fiber ar r} {xs : List (ℕ × ℕ)} {z : Fiber ar r → Fiber ar r → ℕ}
    {c : ℕ}

open Module ThreePlane.Place ThreePlane.Frame ThreePlane.Bridge

variable [Fintype ι] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

include s in
theorem flag_rank_table (σ : Perm ↥(solutions (geometricCell K ι n) a m)) :
    ((∃ g, geometricAction K n m a g = σ) ↔ RankTest Subtype.val σ) ∧
    ((∃ g, geometricAction K n m a g = σ) ↔ AllIntersections Subtype.val σ) := by
  have necessary : (∃ g, geometricAction K n m a g = σ) → AllIntersections Subtype.val σ := by
    rintro ⟨g,rfl⟩
    exact all_of_conjugate g fun _ => rfl
  have sufficient : RankTest Subtype.val σ → ∃ g, geometricAction K n m a g = σ := by
    intro test
    by_cases non : Nonempty ↥(solutions (geometricCell K ι n) a m)
    · obtain ⟨L,_,_,_,ar,hi,u,ht⟩ := packet_bridge_three K s
      have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
      have pos := Nat.card_pos_iff.mpr ⟨non.map u.equiv,q.finite⟩
      rw [image_congr_iff u.same,q.rankTable pos]
      exact (ByRanks.congr (P := centralPair) (T := centralThree)
        u.equiv (u := ((↑) : ℕ → ℤ)) (v := ((↑) : ℕ → ℤ))
        Int.ofNat_injective Int.ofNat_injective u.center ht σ).mpr test
    exact ⟨1,Perm.ext fun x => (non ⟨x⟩).elim⟩
  exact ⟨⟨fun h => (necessary h).small,sufficient⟩,⟨necessary,fun h => sufficient h.small⟩⟩

include s in
theorem incidence_rank_table
    (σ : Perm (GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)))) :
    let V := fun X : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) =>
      underlying (universalRows K n a m) m X.val
    ((∃ g, incidenceAction K n m a g = σ) ↔ RankTest V σ) ∧
    ((∃ g, incidenceAction K n m a g = σ) ↔ AllIntersections V σ) := by
  intro V
  let e := fieldLifts (generic_rows K n m a) s.size
  have image : SameAction (incidenceAction K n m a) (geometricAction K n m a) e :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  have eq (X) : (e X).val = V X := fieldLifts_apply _ _ X
  have small : (∃ g, incidenceAction K n m a g = σ) ↔ RankTest V σ := by
    rw [image_congr_iff image,(flag_rank_table s _).1]
    refine ByRanks.congr (u := id) (v := id) e Function.injective_id
      Function.injective_id ?_ ?_ σ
    · intro X Y
      rw [eq X,eq Y]; rfl
    intro X Y Z
    rw [eq X,eq Y,eq Z]; rfl
  refine ⟨small,fun h => ?_,fun h => small.mpr h.small⟩
  obtain ⟨g,rfl⟩ := h
  refine all_of_conjugate g fun X => ?_
  rw [← eq,← eq]
  exact congrArg Subtype.val (incidence_equivariant K a s.size g X)

end ThreePlane.Exchange
