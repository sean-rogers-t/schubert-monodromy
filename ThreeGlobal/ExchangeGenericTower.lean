module

public import ThreeGlobal.ExchangeConstants
public import ThreeGlobal.ExchangeNumberFlags
public import ThreeGlobal.ExchangeRecoverSchubert
public import ThreeGlobal.ExchangeRecoverOrder

/-!
# Generic flag towers over arbitrary constants of characteristic zero

The arithmetic action here is on the geometric points over the generic
flag coordinates. We use one comparison preserving all pair profiles,
and transport both permutation actions through the comparison. No
claim is made about rational specializations of the flags.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K L ι : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)


include s in
theorem arithmetic_degree (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L] :
    genericDegree K n m a = genericDegree L n m a := by
  obtain ⟨e,_,_⟩ := flag_constants K L s
  exact Nat.card_congr e

private theorem profile_counts
    {e : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L ι n) a m)}
    (prof : ∀ P Q, profile (e P) (e Q) = profile P Q)
    (P : ↥(solutions (geometricCell K ι n) a m)) :
    flagCounts s P = flagCounts s (e P) := by
  have := (geometric_cell_finite K s).1
  have := (geometric_cell_finite L s).1
  exact distribution_congr
    (d := fun X Y : ↥(solutions (geometricCell K ι n) a m) => (k : ℤ) - (profile X Y).1)
    (d' := fun X Y : ↥(solutions (geometricCell L ι n) a m) => (k : ℤ) - (profile X Y).1)
    e (fun X Y => by rw [prof]) P

theorem arithmetic_of_shape (hd : 0 < genericDegree K n m a) :
    ∃ xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      ∀ P : ↥(solutions (geometricCell K ι n) a m), flagCounts s P = towerCounts xs := by
  obtain ⟨e,hg,_,prof⟩ := flag_constants_profile K (AlgebraicClosure K) s
  obtain ⟨_,hi,_⟩ := incidence_constants K (AlgebraicClosure K) s
  have eq : genericDegree K n m a = genericDegree (AlgebraicClosure K) n m a := Nat.card_congr e
  obtain ⟨xs,g,i,counts⟩ := tower_of_shape (AlgebraicClosure K) s (hd.trans_eq eq)
  exact ⟨xs,g.transfer hg.symm,i.transfer hi.symm,
    fun P => (profile_counts s prof P).trans (counts _)⟩

include s in
theorem arithmetic_full (hd : 0 < genericDegree K n m a) :
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) := by
  obtain ⟨_,g,i,_⟩ := arithmetic_of_shape s hd
  exact ⟨g.full,i.full⟩

theorem arithmetic_tower (hd : 0 < genericDegree K n m a) :
    ∃! xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      Reads (geometricAction K n m a) xs ∧ Reads (incidenceAction K n m a) xs ∧
      genericDegree K n m a = towerDegree xs ∧
      imageOrder (geometricAction K n m a) = towerOrder xs ∧
      (centers s).ncard = offDiagonal xs + 1 ∧
      2 * offDiagonal xs ≤ min k m ∧
      (Fintype.card ι ≤ 3 → 3 * offDiagonal xs ≤ min k m) ∧
      ∀ P : ↥(solutions (geometricCell K ι n) a m),
        flagCounts s P = towerCounts xs ∧ decodeCounts (flagCounts s P) = some xs := by
  obtain ⟨xs,g,i,counts⟩ := arithmetic_of_shape s hd
  obtain ⟨two,three⟩ := g.profile_bound s
  refine ⟨xs,⟨g,i,g.reads,i.reads,g.degree,g.order,g.central_count s,two,three,
    fun P => ⟨counts P,?_⟩⟩,fun _ h => h.1.unique g⟩
  rw [counts,g.decodeCounts]

variable (P : ↥(solutions (geometricCell K ι n) a m))

theorem arithmetic_decode_flags (xs : List (ℕ × ℕ)) :
    decodeCounts (flagCounts s P) = some xs ↔ Tower (geometricAction K n m a) xs := by
  obtain ⟨_,g,_,h⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  rw [h P,g.decodeCounts,Option.some.injEq]
  exact ⟨fun eq => eq ▸ g,g.unique⟩

theorem arithmetic_decode_incidence (xs : List (ℕ × ℕ)) :
    decodeCounts (flagCounts s P) = some xs ↔ Tower (incidenceAction K n m a) xs := by
  rw [arithmetic_decode_flags,incidence_tower_iff K s]

end ThreePlane.Place
