module

public import ThreeGlobal.ExchangeLRJointActual
public import ThreeGlobal.ExchangeAlgorithmSearch

/-!
# Bounded rank searches via the mixed-pair Jacobian

Intersections are tested exactly, so maximizing the central entry already
determines a nearest vector. Inclusion is the special case in which the
intersection has the smaller rank. Both searches range over the existing
finite list of bounded rank vectors.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L}
    [Fintype ι] [Encodable ι] [DecidableEq ι]

def meetRank (r : VectorZ ι n) : VectorZ ι n :=
  best (distinct r) fun z => z none

def lowerRank (r c : VectorZ ι n) : VectorZ ι n :=
  best (fun z => decide (euler z c = 0) && nested z r) mass

def upperRank (r w : VectorZ ι n) : VectorZ ι n :=
  best (fun z => decide (euler w (dims ι n - z) = 0) && nested r z) (fun z => -mass z)

variable [CharZero K] [IsAlgClosed L]

theorem nearest (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) :
    meetRank r = rk (X.val ⊓ Y.val) := by
  let l := (candidates ι n).filter (distinct r)
  have mem : rk (X.val ⊓ Y.val) ∈ l :=
    List.mem_filter.mpr ⟨mem_candidates _,(distinct_iff q.free _ _).mpr ⟨X,Y,m.ne e,rfl⟩⟩
  change ((l.argmax fun z => z none).getD 0) = _
  cases eq : (l.argmax fun z => z none) with
  | none =>
    rw [List.argmax_eq_none.mp eq] at mem
    contradiction
  | some z =>
    have hz : z ∈ (l.argmax fun z => z none) := by rw [eq]; rfl
    have le : rk (X.val ⊓ Y.val) none ≤ z none := List.le_of_mem_argmax mem hz
    obtain ⟨Z,W,ne,h⟩ := (distinct_iff q.free r z).mp
      (List.mem_filter.mp (List.argmax_mem hz)).2
    have ht := m.least Z W ne
    have hX := congrFun e.ranks.1 none
    rw [shift,Z.property.2,Pi.sub_apply,h] at ht
    rw [Pi.sub_apply] at hX
    have ed : Edge b Z W := m.center q (by rw [shift,Z.property.2,Pi.sub_apply,h]; omega)
    exact h.symm.trans (ed.ranks.1.trans e.ranks.1.symm)

/-- Agreement with the projector test is used solely in the proof of
correctness for the extremal ranks. -/
private theorem nested_eq (q : Problem K ar r) (u v : VectorZ ι n) :
    nested u v = (Projection.nested u v).solve := by
  let := charZero_of_injective_algebraMap (algebraMap K L).injective
  apply Bool.eq_iff_iff.mpr
  rw [nested_iff q.free,QF.solve_iff _ _ (parameters q),Projection.nested_iff]

theorem greatest (q : Problem K ar r)
    {X : Fiber ar r} {U : Packet ι n L} {c : VectorZ ι n} (h : Lower ar X.val c U) :
    lowerRank r c = rk U := by
  rw [← Algorithm.greatest q h]
  unfold lowerRank Algorithm.lowerRank
  simp only [nested_eq q]

theorem least (q : Problem K ar r)
    {X : Fiber ar r} {R : Packet ι n L} {w : VectorZ ι n} (h : Upper ar X.val w R) :
    upperRank r w = rk R := by
  rw [← Algorithm.least q h]
  unfold upperRank Algorithm.upperRank
  simp only [nested_eq q]

end ThreePlane.Exchange.Algorithm.Joint
