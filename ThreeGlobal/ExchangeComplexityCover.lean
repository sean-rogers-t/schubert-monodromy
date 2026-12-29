module

public import ThreeGlobal.ExchangeComplexityMarkForce
public import ThreeGlobal.ExchangeComplexityPrice
public import ThreeGlobal.ExchangeComplexityRadiusDegree

/-!
# Covering possible intersection sizes

Each short interval contains at most one actual off-diagonal intersection
size. The test keeps information about holes in the set of possible sizes.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

variable [Fintype ι]

open Fast (orbitGap)

private theorem valid {v : VectorZ ι n} {e : Fin d ≃ ι}
    (h : Inside.fitsWith e v z = true) : Inside.Valid v z := by
  rw [Inside.fitsWith] at h
  split at h
  · assumption
  contradiction

abbrev Prices := List (ℕ × ℕ)

def candidates (prices : Prices) (cuts : List (ι → Fin k)) (p : ι → Fin k → ℕ) (m d : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun a => a + orbitGap d ≤ k ∧ ¬Saving.Reject p m a ∧
    (cuts.all fun j => decide (markFloor p m j ≤ a)) = true ∧
    ∀ j ∈ prices, 0 < j.1+j.2 → Saving.admissible j.1 j.2 p m a)

def Covers (g : ℕ) (S U : Finset ℕ) := ∀ a ∈ S, ∃ b ∈ U, b ≤ a ∧ a < b+g

theorem gap_pos (d : ℕ) : 0 < orbitGap d := by unfold orbitGap; split <;> decide

variable [Encodable ι] [DecidableEq ι] {L : Type} [Field K] [Field L] [Algebra K L]
  [CharZero K] [IsAlgClosed L] {ar : ι → Arrows n L} {xs : List (ℕ × ℕ)}

theorem orbit_cover {prices : Prices} {cuts : List (ι → Fin k)} (s : Shape p n m) (q : Problem K ar (ranks (heights s) k))
    (t : Tower (ThreePlane.Exchange.action K ar (ranks (heights s) k)) xs)
    {U : Finset ℕ} (cov : Covers (orbitGap (Fintype.card ι)) (candidates prices cuts p m (Fintype.card ι)) U) :
    offDiagonal xs ≤ U.card := by
  let r := ranks (heights s) k
  let g := orbitGap (Fintype.card ι)
  let dist (u : Fiber ar r × Fiber ar r) := shift u.1.val u.2.val none
  let loc (u) := (r none - dist u).toNat
  have valAt (u) : r none - dist u = rk (u.1.val ⊓ u.2.val) none := by
    simp [dist,Exchange.shift,u.1.property.2]
  have inside (u) : 0 ≤ r none - dist u := (valAt u).symm ▸ rk_nonneg _ _
  have bounds (u) : (loc u : ℤ) + dist u = k := by
    dsimp only [loc]
    rw [Int.toNat_of_nonneg (inside u),sub_add_cancel]
    rfl
  have available (u) (h : dist u ≠ 0) : loc u ∈ candidates prices cuts p m (Fintype.card ι) := by
    obtain ⟨A,B⟩ := u
    have gt : 0 < dist (A,B) := lt_of_le_of_ne (shift_nonneg _ _ none) (Ne.symm h)
    have gd := Fast.Radius.space q A A A B (by rw [shift_self]; exact gt)
    rw [shift_self,Pi.zero_apply,zero_add] at gd
    change (g : ℤ) ≤ dist (A,B) at gd
    have eq := bounds (A,B)
    have pos : 0 < g := gap_pos _
    have o : DP.Ordinary r :=
      ⟨Pure.complex_copy q A,Inside.increasing s,Inside.increasing_complement s⟩
    let e := (Fintype.equivFin ι).symm
    have hit := (o.meet e (rk (A.val ⊓ B.val))).mpr
      ((Joint.pair_iff q.free _ _ _).mpr ⟨A,B,rfl⟩)
    have cent : rk (A.val ⊓ B.val) none = loc (A,B) :=
      (valAt (A,B)).symm.trans (Int.toNat_of_nonneg (inside (A,B))).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, Saving.possible s hit cent, ?_, ?_⟩
    · change loc (A,B) + g ≤ k
      omega
    · apply List.all_eq_true.mpr
      intro j _
      apply decide_eq_true
      exact (marks_force s q A B j).trans_eq cent
    · intro j _ hpos
      let z := rk (A.val ⊓ B.val)
      change euler z (dims ι n - (r+r-z)) = 0 ∧
        Inside.fitsWith e r z = true ∧ Inside.fitsWith e (dims ι n-r) (r-z) = true at hit
      exact Saving.paid s (valid hit.2.1) (valid hit.2.2).2 cent (Joint.Fast.meet_euler q A B) hpos
  have coding (u) : ∃ c : Option (↥U), match c with
      | none => dist u = 0
      | some b => b.val ≤ loc u ∧ loc u < b.val+g := by
    by_cases h : dist u = 0
    · exact ⟨none,h⟩
    obtain ⟨b,hb,lo,hi⟩ := cov _ (available u h)
    exact ⟨some ⟨b,hb⟩,lo,hi⟩
  choose code fit using coding
  have same (u v) (h : code u = code v) : dist u = dist v := by
    have a := fit u
    have b := fit v
    rw [h] at a
    cases hc : code v with
    | none =>
      rw [hc] at a b
      exact Eq.trans a (Eq.symm b)
    | some c =>
      rw [hc] at a b
      change c.val ≤ loc u ∧ loc u < c.val+g at a
      change c.val ≤ loc v ∧ loc v < c.val+g at b
      have after (x y) (lt : dist x < dist y) :
          dist x + (g : ℤ) ≤ dist y := Fast.Radius.space q _ _ _ _ lt
      have hu := bounds u
      have hv := bounds v
      rcases lt_trichotomy (dist u) (dist v) with lt|eq|lt
      · have := after u v lt
        omega
      · exact eq
      have := after v u lt
      omega
  let f (z : Quotient (allPairs (ThreePlane.Exchange.action K ar r))) := code z.out
  have inj : Function.Injective f := by
    intro z w h
    have eq := same z.out w.out h
    have he : Quotient.mk (allPairs (ThreePlane.Exchange.action K ar r)) z.out = Quotient.mk _ w.out :=
      Quotient.sound (q.pair_center _ _ _ _ eq)
    exact z.out_eq.symm.trans (he.trans w.out_eq)
  have bd := Nat.card_le_card_of_injective f inj
  change rankAll (ThreePlane.Exchange.action K ar (ranks (heights s) k)) ≤ Nat.card (Option (↥U)) at bd
  rw [t.rank,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe] at bd
  omega

end ThreePlane.Compute.LR.Separation
