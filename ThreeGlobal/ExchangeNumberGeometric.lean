module

public import ThreeGlobal.ExchangeNumberAdvance
public import ThreeGlobal.ExchangeStairs
public import ThreeGlobal.ExchangeAlign

/-!
# The geometric order of all pair orbits

Each consecutive pair of numbers has an inertia witness over a single
divisor. Across different parents we lift only two marked packets. The
relative signs compare their distances before and after switching.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t : VectorZ ι n} {f : fixing K ar}

variable [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

/-- The ordered list will be read from the distance alone. This
stronger inductive statement also supplies one local witness for each
strict inequality. -/
theorem Problem.numbering (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r)) :
    ∃ xs z, Numbering (action K ar r) xs z ∧
      Steps (action K ar r) dist₀ (arrowInertia K ar) z (offDiagonal xs) := by
  classical
  induction r using WellFounded.induction
      (measure (fun t => Nat.card (Fiber ar t))).wf with
  | h r ih =>
    obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp pos
    rcases subsingleton_or_nontrivial (Fiber ar r) with trivial|many
    · exact ⟨[],_,.point ⟨X,fun _ => Subsingleton.elim _ _⟩,fun u h =>
        (Nat.not_lt_zero u h).elim⟩
    obtain ⟨t,b,p,more,less,I,Λ,fi,fl,j,o,e,v,full,lo,hi,s,near,proj,eq,gap,marks,alt⟩ :=
      q.stairs
    obtain ⟨xs,y,num,steps⟩ := ih t less p more
    obtain ⟨ys,w,prev,size,cut⟩ := num.remove_step full j hi eq alt
    have gen : Generates (action K ar r) (arrowInertia K ar) := by
      intro a
      obtain ⟨k,hk,ha⟩ := q.interpolate_inertia a
      exact ⟨k,hk,ha.symm⟩
    rw [size] at steps
    refine ⟨_,_,.layer prev lo hi s,cut.lift prev s lo hi eq proj near gen
      (fun _ hh => (q.inertia_signed hh).involutive)
      (fun _ hh => (q.inertia_signed hh).comparison dist₀_invariant) ?_ steps⟩
    intro f hf U V mu mv iu iv lt
    obtain ⟨A,ha,ax⟩ := marks U
    obtain ⟨B,hb,by'⟩ := marks V
    have change (P : Fiber ar r) (W : Fiber ar t) (hp : (e P).1 = v W)
        (iw : o f (v W) ≠ v W) :
        action K ar r f P ≠ P ∧ b none < dist₀ P (action K ar r f P) := by
      have diff : (e P).1 ≠ (e (action K ar r f P)).1 := by
        rw [proj,hp]
        exact iw.symm
      exact ⟨fun h => diff (by rw [h]),gap _ _ diff⟩
    obtain ⟨mA,lA⟩ := change A U ha iu
    obtain ⟨mB,lB⟩ := change B V hb iv
    exact ⟨A,B,ha,hb,mA,mB,q.compare_marks_of_offset p hf mA mB mu mv ax by' lA lB lt⟩

end ThreePlane.Exchange
