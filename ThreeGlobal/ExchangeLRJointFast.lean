module

public import ThreeGlobal.ExchangeLRJointFastTests

/-!
# Pruned mixed-pair rank searches

The center has its geometric dimension bounds. Each subsequent coordinate
is selected in a constrained integer interval using the preceding target
and local jumps. Relative Euler tests precede the polynomial Jacobian.
The extremal vector is the first hit, so the search need not inspect all
witnesses or store the Cartesian product of choices.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r b : VectorZ ι n} [Fintype ι]

omit [Fintype ι] in
private theorem bounded (U : Packet ι n L) : rk U ≤ dims ι n :=
  (rk_mono (show U ≤ ⊤ from le_top)).trans_eq rk_top

variable [Encodable ι] [DecidableEq ι]

def meetRank (r : VectorZ ι n) : VectorZ ι n :=
  search true (meetMin r none, r none - 2) (meetLimits r) (meetTest r)

def lowerRank (r c : VectorZ ι n) : VectorZ ι n :=
  search true (0, r none) (lowerLimits r c) (lowerTest r c)

def upperRank (r w : VectorZ ι n) : VectorZ ι n :=
  search false (r none, dims ι n none) (upperLimits r w) (upperTest r w)

variable [CharZero K] [IsAlgClosed L]

omit [Encodable ι] [DecidableEq ι] in
theorem meet_ceiling_center (q : Problem K ar r) (X Y : Fiber ar r) (ne : X ≠ Y) :
    rk (X.val ⊓ Y.val) none ≤ r none - 2 := by
  have sq := q.squares X Y X X
  rw [shift_self,sub_zero] at sq
  have nn : 0 ≤ shift X.val Y.val none := shift_nonneg X.val Y.val _
  have gap : 2 ≤ shift X.val Y.val none := by
    by_contra! small
    exact ne ((shift_eq_zero X Y).mp (euler_gap _ sq (by omega) (by omega)))
  rw [shift,X.property.2,Pi.sub_apply] at gap
  omega

theorem nearest (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) :
    meetRank r = rk (X.val ⊓ Y.val) := by
  have hit (z : VectorZ ι n) (h : meetTest r z = true) :=
    (distinct_iff q.free r z).mp (Bool.and_eq_true_iff.mp h).2
  refine search_eq (rk_nonneg _) (meet_ok q X Y (m.ne e))
    ⟨meet_floor X Y _,meet_ceiling_center q X Y (m.ne e)⟩ (meet_available q X Y) ?_ ?_
  · intro z h
    obtain ⟨P,Q,ne,rfl⟩ := hit z h
    have le := m.least P Q ne
    rw [← show shift X.val Y.val = b from e] at le
    simp only [shift,X.property.2,P.property.2,Pi.sub_apply] at le
    change rk (P.val ⊓ Q.val) none ≤ rk (X.val ⊓ Y.val) none
    omega
  intro z h eq v
  obtain ⟨P,Q,_,rfl⟩ := hit z h
  have edge : Edge b P Q := m.center q (by
    rw [← show shift X.val Y.val = b from e,shift,shift,P.property.2,X.property.2,
      Pi.sub_apply,Pi.sub_apply,eq])
  rw [edge.ranks.1,e.ranks.1]

theorem greatest (q : Problem K ar r)
    {X : Fiber ar r} {U : Packet ι n L} {c : VectorZ ι n} (h : Lower ar X.val c U) :
    lowerRank r c = rk U := by
  have le : rk U ≤ r := (rk_mono h.le).trans_eq X.property.2
  exact search_eq (rk_nonneg _) (lower_ok q X h) ⟨rk_nonneg _ _,le _⟩
    (lower_available q X h) (fun z hz => lower_best q X h z hz _)
    (fun z hz _ v => lower_best q X h z hz v)

theorem least (q : Problem K ar r)
    {X : Fiber ar r} {R : Packet ι n L} {w : VectorZ ι n} (h : Upper ar X.val w R) :
    upperRank r w = rk R := by
  have le : r ≤ rk R := X.property.2.symm.le.trans (rk_mono h.le)
  exact search_eq (rk_nonneg _) (upper_ok q X h) ⟨le _,bounded _ _⟩
    (upper_available q X h) (fun z hz => neg_le_neg (upper_best q X h z hz _))
    (fun z hz _ v => neg_le_neg (upper_best q X h z hz v))

theorem meetRank_eq (q : Problem K ar r) (m : Minimum ar r b) :
    meetRank r = Joint.meetRank r := by
  obtain ⟨X,Y,e⟩ := m.attains
  exact (nearest q m e).trans (Joint.nearest q m e).symm

theorem lowerRank_eq (q : Problem K ar r)
    {X : Fiber ar r} {U : Packet ι n L} {c : VectorZ ι n} (h : Lower ar X.val c U) :
    lowerRank r c = Joint.lowerRank r c :=
  (greatest q h).trans (Joint.greatest q h).symm

theorem upperRank_eq (q : Problem K ar r)
    {X : Fiber ar r} {R : Packet ι n L} {w : VectorZ ι n} (h : Upper ar X.val w R) :
    upperRank r w = Joint.upperRank r w :=
  (least q h).trans (Joint.least q h).symm

end ThreePlane.Exchange.Algorithm.Joint.Fast
