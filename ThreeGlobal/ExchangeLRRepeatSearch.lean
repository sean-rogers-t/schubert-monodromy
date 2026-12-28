module

public import ThreeGlobal.ExchangeLRRepeatGrouped
public import ThreeGlobal.ExchangeLRRepeatLimits

/-! Early-exit searches with a single branch at repeated labels. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm Algorithm.Joint.Fast

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r b w : VectorZ ι n} {U R : Packet ι n L}
    [Fintype ι] [Encodable ι] [DecidableEq ι]

def meetRank (accept : VectorZ ι n → Bool) (r : VectorZ ι n) : VectorZ ι n :=
  search true (meetMin r none,r none - 2) (limits r (meetLimits r)) accept

def lowerRank (accept : VectorZ ι n → Bool) (r c : VectorZ ι n) : VectorZ ι n :=
  search true (0,r none) (limits r (lowerLimits r c)) accept

def upperRank (accept : VectorZ ι n → Bool) (r w : VectorZ ι n) : VectorZ ι n :=
  search false (r none,dims ι n none) (limits r (upperLimits r w)) accept

variable [CharZero K] [IsAlgClosed L] {accept : VectorZ ι n → Bool}

theorem nearest_of (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) (h : accept = meetTest r)
    {base : Limits ι n}
    (avail : ∀ a y, Agrees y (rk (X.val ⊓ Y.val)) →
      (base a y).1 ≤ rk (X.val ⊓ Y.val) (armSource a) ∧
        rk (X.val ⊓ Y.val) (armSource a) ≤ (base a y).2) :
    search true (meetMin r none,r none - 2) base accept = rk (X.val ⊓ Y.val) := by
  subst accept
  have hit (z : VectorZ ι n) (hz : meetTest r z = true) :=
    (Joint.distinct_iff q.free r z).mp (Bool.and_eq_true_iff.mp hz).2
  refine search_eq (rk_nonneg _) (meet_ok q X Y (m.ne e))
    ⟨meet_floor X Y _,meet_ceiling_center q X Y (m.ne e)⟩ avail ?_ ?_
  · intro z hz
    obtain ⟨P,Q,ne,rfl⟩ := hit z hz
    have le := m.least P Q ne
    rw [← show shift X.val Y.val = b from e] at le
    simp only [shift,X.property.2,P.property.2,Pi.sub_apply] at le
    change rk (P.val ⊓ Q.val) none ≤ rk (X.val ⊓ Y.val) none
    omega
  intro z hz eq v
  obtain ⟨P,Q,_,rfl⟩ := hit z hz
  have edge : Edge b P Q := m.center q (by
    rw [← show shift X.val Y.val = b from e,shift,shift,P.property.2,X.property.2,
      Pi.sub_apply,Pi.sub_apply,eq])
  rw [edge.ranks.1,e.ranks.1]

theorem greatest_of (q : Problem K ar r) {X : Fiber ar r}
    (u : Lower ar X.val w U) (h : accept = lowerTest r w) {base : Limits ι n}
    (avail : ∀ a y, Agrees y (rk U) →
      (base a y).1 ≤ rk U (armSource a) ∧ rk U (armSource a) ≤ (base a y).2) :
    search true (0,r none) base accept = rk U := by
  subst accept
  have le : rk U ≤ r := (rk_mono u.le).trans_eq X.property.2
  exact search_eq (rk_nonneg _) (lower_ok q X u) ⟨rk_nonneg _ _,le _⟩ avail
    (fun z hz => lower_best q X u z hz _) (fun z hz _ v => lower_best q X u z hz v)

theorem least_of (q : Problem K ar r) {X : Fiber ar r}
    (u : Upper ar X.val w R) (h : accept = upperTest r w) {base : Limits ι n}
    (avail : ∀ a y, Agrees y (rk R) →
      (base a y).1 ≤ rk R (armSource a) ∧ rk R (armSource a) ≤ (base a y).2) :
    search false (r none,dims ι n none) base accept = rk R := by
  subst accept
  have le : r ≤ rk R := X.property.2.symm.le.trans (rk_mono u.le)
  have hi : rk R ≤ dims ι n := (rk_mono (show R ≤ ⊤ from le_top)).trans_eq rk_top
  exact search_eq (rk_nonneg _) (upper_ok q X u) ⟨le _,hi _⟩ avail
    (fun z hz => neg_le_neg (upper_best q X u z hz _))
    (fun z hz _ v => neg_le_neg (upper_best q X u z hz v))

theorem nearest (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) (h : accept = meetTest r) :
    meetRank accept r = rk (X.val ⊓ Y.val) :=
  nearest_of q m e h (available (grouped_meet q X Y) (meet_available q X Y))

theorem greatest (q : Problem K ar r) {X : Fiber ar r}
    (u : Lower ar X.val w U) (g : Grouped r w) (h : accept = lowerTest r w) :
    lowerRank accept r w = rk U :=
  greatest_of q u h (available (grouped_lower q u g) (lower_available q X u))

theorem least (q : Problem K ar r) {X : Fiber ar r}
    (u : Upper ar X.val w R) (g : Grouped r w) (h : accept = upperTest r w) :
    upperRank accept r w = rk R :=
  least_of q u h (available (grouped_upper q u g) (upper_available q X u))

end ThreePlane.Compute.LR.Repeat
