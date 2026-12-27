module

public import ThreeGlobal.ExchangeNumberGeometric
public import ThreeGlobal.ExchangeNumberDistribution
public import ThreeGlobal.ExchangeRecoverSchubert
public import ThreeGlobal.ExchangeConnected

/-!
# Decoding an ordinary Schubert problem from one row of distances

Remove the diagonal, sort the distinct values of k − dim(P ∩ Q)
and count the solutions at each value. All choices of the initial
solution give the same list. Ordering the values matters.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover
open ThreePlane.Duality ThreePlane.Pair

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k m n : ℕ}
    {a : ι → Fin k → ℕ} (s : Shape a n m)

/-- Off-diagonal valencies in decreasing order of the intersection dimension. -/
def flagCounts (s : Shape a n m) (P : ↥(solutions (geometricCell K ι n) a m)) : List ℕ :=
  letI := (geometric_cell_finite K s).1
  distribution (fun H Q : ↥(solutions (geometricCell K ι n) a m) =>
    (k : ℤ) - (profile H Q).1) P

variable [IsAlgClosed K]

theorem tower_of_shape (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (s : Shape a n m) (pos : 0 < genericDegree K n m a) :
    ∃ xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      ∀ P : ↥(solutions (geometricCell K ι n) a m), flagCounts s P = towerCounts xs := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have card : genericDegree K n m a = Nat.card (Fiber ar (ranks (heights s) k)) :=
    Nat.card_congr u.equiv
  obtain ⟨xs,z,r,steps⟩ := q.numbering (card ▸ pos)
  have t := r.tower.transfer u.same.symm
  refine ⟨xs,t,(incidence_tower_iff K s).mpr t,fun P => ?_⟩
  have := q.finite
  have := (geometric_cell_finite K s).1
  exact (distribution_congr (d := fun H Q => (k : ℤ) - (profile H Q).1) (d' := dist₀)
    u.equiv (fun A B => (u.central A B).symm) P).trans (r.distribution dist₀_invariant steps _)

variable (P : ↥(solutions (geometricCell K ι n) a m))

theorem decode_flags (xs : List (ℕ × ℕ)) :
    decodeCounts (flagCounts s P) = some xs ↔ Tower (geometricAction K n m a) xs := by
  obtain ⟨ys,t,_,h⟩ := tower_of_shape K s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  rw [h P,t.decodeCounts,Option.some.injEq]
  exact ⟨fun eq => eq ▸ t,t.unique⟩

theorem decode_incidence (xs : List (ℕ × ℕ)) :
    decodeCounts (flagCounts s P) = some xs ↔ Tower (incidenceAction K n m a) xs := by
  rw [decode_flags,incidence_tower_iff K s]

theorem decode_reading (xs : List (ℕ × ℕ)) :
    decodeCounts (flagCounts s P) = some xs ↔ Reads (geometricAction K n m a) xs := by
  obtain ⟨ys,t,_,_⟩ := tower_of_shape K s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  rw [decode_flags,t.full.tower_iff_reads]

theorem flagCounts_classify {F J : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype J] {l o h : ℕ} {b : J → Fin l → ℕ} (t : Shape b o h)
    (Q : ↥(solutions (geometricCell F J o) b h)) :
    flagCounts s P = flagCounts t Q ↔
      ∃ e, SameAction (geometricAction K n m a) (geometricAction F o h b) e := by
  obtain ⟨xs,tx,_,hx⟩ := tower_of_shape K s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  obtain ⟨ys,ty,_,hy⟩ := tower_of_shape F t (Nat.card_pos_iff.mpr
    ⟨⟨Q⟩,(geometric_cell_finite F t).1⟩)
  rw [hx P,hy Q,tx.counts_classify ty]

end ThreePlane.Exchange.Wreath
