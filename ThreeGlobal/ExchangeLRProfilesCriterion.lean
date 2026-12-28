module

public import ThreeGlobal.ExchangeLRProfilesDominant
public import ThreeGlobal.ExchangeLRJointFast

/-! The two smaller inclusion tests are sufficient as well as necessary for an exact pair profile. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Algorithm
variable [Fintype ι] [Encodable ι] [DecidableEq ι]

theorem below [CharZero K] [IsAlgClosed L] (q : Problem K ar r) (H : Fiber ar r)
    (a : VectorZ ι n) : Joint.nested a r = true ↔ ∃ A : Fiber ar a, A.val ≤ H.val := by
  rw [Joint.nested_iff q.free]
  refine ⟨?_,fun ⟨A,h⟩ => ⟨A,H,h⟩⟩
  rintro ⟨A,P,h⟩
  obtain ⟨g,hg⟩ := q.orbit P H
  refine ⟨ThreePlane.Exchange.action K ar a g A,?_⟩
  rw [← hg,action_val,action_val]
  exact (move g).monotone h

theorem above [CharZero K] [IsAlgClosed L] (q : Problem K ar r) (H : Fiber ar r)
    (a : VectorZ ι n) : Joint.nested r a = true ↔ ∃ A : Fiber ar a, H.val ≤ A.val := by
  rw [Joint.nested_iff q.free]
  refine ⟨?_,fun ⟨A,h⟩ => ⟨H,A,h⟩⟩
  rintro ⟨P,A,h⟩
  obtain ⟨g,hg⟩ := q.orbit P H
  refine ⟨ThreePlane.Exchange.action K ar a g A,?_⟩
  rw [← hg,action_val,action_val]
  exact (move g).monotone h

variable {u : ι → Arrows n ℂ}

theorem sufficient (q : Problem ℚ u r) (H : Fiber u r) (a : VectorZ ι n)
    (zero : euler a (dims ι n - (r+r-a)) = 0)
    (lo : Joint.nested a r = true) (hi : Joint.nested r (r+r-a) = true) :
    Joint.pair r r a = true := by
  obtain ⟨A,ax⟩ := (below q H _).mp lo
  obtain ⟨B,xb⟩ := (above q H _).mp hi
  obtain ⟨Y,M,meet,join,mx,my',cm⟩ := split_at q.free (H.balanced q.zero)
    A.property.1 B.property.1 ax xb
  have y : rk Y = r := by
    have z := rk_sup H.val Y
    rw [join,meet,H.property.2,A.property.2,B.property.2] at z
    exact add_left_cancel (a := r) (sub_left_inj.mp z.symm)
  obtain ⟨R,keep,cx,cy⟩ := swap (H.property.2.trans y.symm) mx my' cm
  have he : excess (ThreePlane.Exchange.joint H.val Y) = 0 := by
    rw [joint_excess,meet,join,H.property.2,y,A.property.2,B.property.2,q.zero,zero]
    simp
  simpa only [meet,A.property.2,H.property.2,y] using dominant keep cx cy he

/-- The dimension equation plus two ordinary subobject questions. The
two inclusion witnesses need not come with a common extension. -/
theorem criterion (q : Problem ℚ u r) (H : Fiber u r) (a : VectorZ ι n) :
    Joint.pair r r a = true ↔
      euler a (dims ι n - (r+r-a)) = 0 ∧ Joint.nested a r = true ∧
        Joint.nested r (r+r-a) = true := by
  refine ⟨?_,fun h => sufficient q H a h.1 h.2.1 h.2.2⟩
  intro h
  obtain ⟨X,Y,rfl⟩ := (Joint.pair_iff q.free r r a).mp h
  refine ⟨(Joint.Fast.meet_euler q X Y).1,?_,?_⟩
  · exact (below q X _).mpr
      ⟨⟨_,X.property.1.inf Y.property.1,rfl⟩,inf_le_left⟩
  exact (above q X _).mpr ⟨⟨_,X.property.1.sup Y.property.1,by
    rw [rk_sup,X.property.2,Y.property.2]⟩,le_sup_left⟩

end ThreePlane.Compute.LR.Profiles
