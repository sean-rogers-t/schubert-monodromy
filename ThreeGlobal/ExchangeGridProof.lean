module

public import ThreeGlobal.ExchangeGridTable
public import ThreeGlobal.ExchangeThreeMark

/-!
# Pair dimensions and equilateral triples determine every permutation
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

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed K]
  {σ : Perm (Fiber ar r)}

theorem Problem.anchors (q : Problem K ar r)
    (a : OrderedNumbers (action K ar r) xs dist₀ z)
    (h : ByRanks centralPair centralThree σ) :
    Anchors (action K ar r) z σ := by
  intro c cut X Y V xy xv far
  let b := shift X.val Y.val
  have e : Edge b X Y := rfl
  obtain ⟨t,f,u⟩ := q.reduce ⟨X,Y,e⟩
  obtain ⟨Z,xz,yz,low⟩ := u.triangle_at a cut e xy xv far
  have ez := (q.same_number a.1 e).mpr (xz.trans xy.symm)
  have dz := (q.same_number a.1 e).mpr (yz.trans xy.symm)
  obtain ⟨g,gx,gy⟩ := (a.1.orbit _ _ _ _).mpr (h.preserves_num a X Y)
  let W := action K ar r g (σ Z)
  have ew : Edge b X W := by
    apply (q.same_number a.1 e).mpr
    change z X (action K ar r g (σ Z)) = _
    have m := a.1.invariant g (σ X) (σ Z)
    rw [gx,h.preserves_num a,xz] at m
    exact m.trans xy.symm
  have dw : Edge b Y W := by
    apply (q.same_number a.1 e).mpr
    have m := a.1.invariant g (σ Y) (σ Z)
    rw [gy,h.preserves_num a,yz] at m
    exact m.trans xy.symm
  have same := (u.triple_fix e ez dz ew dw (h.correct g gx gy e ez dz)).mp low
  have bound : dist₀ Z W ≤ dist₀ X Y := u.near_of_common ez (low.symm.trans same) none
  refine ⟨g,Z,gx,gy,xz,yz,?_⟩
  change z Z W ≤ c
  rw [← xy,← not_lt,← a.2,not_lt]
  exact bound

theorem Problem.rankTable (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r))
    (σ : Perm (Fiber ar r)) :
    (∃ g, action K ar r g = σ) ↔ ByRanks centralPair centralThree σ := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ranks_of_action g
  intro h
  obtain ⟨xs,z,r,steps⟩ := q.numbering pos
  have a := r.ordered dist₀_invariant steps
  exact r.lift_of_anchors σ (h.preserves_num a) (q.anchors a h)

end ThreePlane.Exchange
