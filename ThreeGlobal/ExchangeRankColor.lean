module

public import ThreeGlobal.BranchBendQuotient
public import ThreeGlobal.ExchangeWreathColorStep
public import ThreeGlobal.RankObstructionDual

/-!
# From rank invariants of marked points to the exclusion of synchronized labels

The invariant uses either the kernel on the subobject or the image on
the quotient. We keep the original arrow directions in both cases.
The exclusion of mutual dependence and separation inside one clique
are consequences. Construction and specialization of the rank
invariants themselves are additional geometric hypotheses.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath Block Obstruction
variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed K]
    {f : Fiber ar r → Fiber ar t} {g : fixing K ar}

omit [IsAlgClosed K] in
theorem CliqueMap.distance (c : CliqueMap K ar r b t f) (q : Problem K ar r)
    (m : Minimum ar r b) : CliqueDistance f dist₀ (b none) where
  within X Y ne same := congrFun (((c.cliques X Y).mp same).resolve_left ne) none
  across X Y h := by
    rcases m.edge_or_gt (fun _ _ => m.center q) (fun e => h (congrArg f e)) with e|e
    · exact (h ((c.cliques X Y).mpr (.inr e))).elim
    exact e

variable {E C : Type} {rev : Bool} [Field E] [Algebra K E] [IsAlgClosed E]
    {u : ArmVertex ι n → ℕ} {M : Family u E} {color : Fiber ar r → C}

/-- These are geometric hypotheses just at the complete step. -/
structure RankIncidence (K : Type) [Field K] [Algebra K L] [Algebra K E]
    (ar : ι → Arrows n L) (r b : VectorZ ι n) (color : Fiber ar r → C)
    (g : fixing K ar) (p : SideTest M rev) : Prop where
  big : Cardinal.aleph0 ≤ Algebra.trdeg K E
  generic : AlgebraicIndependent K (values M)
  rank : p.key = SideTest.slot u rev b
  stable : ∀ h x y, color x = color y → color (action K ar r h x) = color (action K ar r h y)
  equal : ∀ x y, x ≠ y → color x = color y →
    p.Descends (SideTest.slot u rev (shift x.val y.val))
  nearest : ∀ h, EqualOnShorter (action K ar r (h*g*h⁻¹)) dist₀ color
  specialize : ∀ h ∈ arrowInertia K ar, ShorterRule (action K ar r h) dist₀ color
  shorter : ∀ h ∈ arrowInertia K ar, ∀ x y, let w := action K ar r h
    w x ≠ x → w y ≠ y → x ≠ y → w x ≠ y → Edge b x y →
    dist₀ x y < dist₀ x (w y) →
    ∃ z : SideTest M rev, z.key = SideTest.slot u rev (shift x.val (w x).val) ∧ z.Descends p.key

theorem RankIncidence.toData {p : SideTest M rev}
    (a : RankIncidence K ar r b color g p)
    (q : Problem K ar r) (m : Minimum ar r b) (c : CliqueMap K ar r b t f) :
    RankData (action K ar r) f dist₀ (b none) color g (arrowInertia K ar) := by
  classical
  have forbid (z : SideTest M rev) (s : z.Descends z.key) : False :=
    SideTest.mutual_impossible a.big a.generic s s
  have self (x y : Fiber ar r) (e : dist₀ x y = b none) :
      SideTest.slot u rev (shift x.val y.val) = p.key := by
    rw [a.rank, show shift x.val y.val = b from m.center q e]
  refine ⟨a.stable,?_,a.nearest,a.specialize,?_⟩
  · intro x y eq same
    by_contra ne
    exact forbid p ((self x y ((c.distance q m).within x y ne eq)) ▸ a.equal x y ne same)
  intro h hh
  let R (i j : ℤ) : Prop :=
    if i = b none then ∃ x y : Fiber ar r, dist₀ x y = j ∧ p.Descends (SideTest.slot u rev (shift x.val y.val))
    else ∃ x y : Fiber ar r, dist₀ x y = i ∧ ∃ z : SideTest M rev,
      z.key = SideTest.slot u rev (shift x.val y.val) ∧ z.Descends p.key
  refine ⟨R,?_,?_,?_⟩
  · intro x y ne same
    unfold R
    rw [ite_eq_left rfl]
    exact ⟨x,y,rfl,a.equal x y ne same⟩
  · intro x y hx hy ne dif near short
    obtain ⟨z,ker,cross⟩ := a.shorter h hh x y hx hy ne dif (m.center q near) short
    unfold R
    split_ifs with eq
    · exact (forbid z ((ker.trans (self _ _ eq)) ▸ cross)).elim
    exact ⟨x,_,rfl,z,ker,cross⟩
  intro v A B
  unfold R at A B
  rw [ite_eq_left rfl] at A
  obtain ⟨x,y,hxy,l⟩ := A
  split_ifs at B with eq
  · exact forbid p ((self _ _ (hxy.trans eq)) ▸ l)
  obtain ⟨z,w,hzw,k,hk,rk⟩ := B
  have same : k.key = SideTest.slot u rev (shift x.val y.val) := by
    rw [hk,q.gap z w x y (hzw.trans hxy.symm)]
  exact SideTest.mutual_impossible a.big a.generic (show p.Descends k.key by rwa [same]) rk

end ThreePlane.Exchange
