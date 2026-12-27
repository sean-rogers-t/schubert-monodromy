module

public import ThreeGlobal.ExchangeRankColor
public import ThreeGlobal.ExchangePresent
public import ThreeGlobal.ExchangeInduction

/-!
# Reduction of the full conjecture to the geometric rank-invariant construction

The only hypothesis beyond a nonempty balanced generic problem concerns
one rank color per nearest vertical generator at a complete step lacking
an isolated swap. In particular there are no hypotheses on noncomplete
steps, generation by inertia, or comparison of signs across ranks.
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

def HasRankIncidence (K : Type) [Field K] [Algebra K L]
    (ar : ι → Arrows n L) (r b : VectorZ ι n) (g : fixing K ar) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsAlgClosed E)
    (u : ArmVertex ι n → ℕ) (M : Family u E) (rev : Bool) (p : SideTest M rev)
    (C : Type) (color : Fiber ar r → C), RankIncidence K ar r b color g p

theorem CliqueMap.full_of_rank (c : CliqueMap K ar r b t f)
    (q : Problem K ar r) (m : Minimum ar r b) (sw : ¬ SimpleSwap K ar r b)
    (small : Full (action K ar t))
    (gens : GeneratorData (action K ar r) (action K ar t) f dist₀ dist₀ (arrowInertia K ar))
    (hg : g ∈ arrowInertia K ar) (edge : Edge b X (action K ar r g X))
    (data : HasRankIncidence K ar r b g) : Full (action K ar r) := by
  classical
  obtain ⟨E,_,_,_,u,M,rev,p,C,color,rank⟩ := data
  obtain ⟨J,Λ,H,_,_,_,v,j,a,old,prev,lo,hi,edges⟩ :=
    c.target.present (q.nontrivial_quotient m c sw) small
  let Y := {T // f T = f X}
  let x : Y := ⟨X,rfl⟩
  let y : Y := ⟨_,((c.cliques X _).mpr (Or.inr edge)).symm⟩
  have : Nontrivial Y := ⟨x,y,fun h => m.ne edge (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Y
  let charts := fun i => (c.equip X i).some.symm
  have seed := c.signed_of_inertia q m hg edge
  exact (seed.color_stage dist₀_invariant c.equivariant (c.orbital q) (m.ne edge).symm
    charts (c.distance q m) (rank.toData q m c) gens old prev lo hi edges).2

def RankConstruction (K : Type) [Field K] [Algebra K L]
    (ar : ι → Arrows n L) : Prop :=
  ∀ r b, Problem K ar r → Minimum ar r b → ¬ SimpleSwap K ar r b →
    ∀ X : Fiber ar r, ¬ Missing b X →
    ∀ g ∈ arrowInertia K ar, Edge b X (action K ar r g X) → HasRankIncidence K ar r b g

theorem Problem.full_of_rank (q : Problem K ar r)
    (seed : RankConstruction K ar) (pos : 0 < Nat.card (Fiber ar r)) :
    Full (action K ar r) := by
  classical
  induction r using WellFounded.induction
    (measure (fun t => Nat.card (Fiber ar t))).wf with
  | h r ih =>
    obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp pos
    rcases subsingleton_or_nontrivial (Fiber ar r) with trivial|many
    · exact .point ⟨X,fun _ => Subsingleton.elim _ _⟩
    obtain ⟨b,m⟩ := q.minimum
    by_cases nc : Missing b X
    · exact q.noncomplete_full m nc (fun z p hz hl => ih z hl p hz)
    obtain ⟨z,f,c,_,_,gens⟩ := q.complete_generators m nc
    have positive : 0 < Nat.card (Fiber ar z) := Nat.card_pos_iff.mpr ⟨⟨f X⟩,c.target.finite⟩
    have small := ih z (c.smaller q m) c.target positive
    by_cases sw : SimpleSwap K ar r b
    · exact c.lift_full q m sw small
    obtain ⟨Y,e⟩ := m.neighbor q X
    obtain ⟨g,hg,_,_,edge⟩ := vertical_exists.in_clique q m c e
    exact c.full_of_rank q m sw small gens hg edge (seed r b q m sw X nc g hg edge)

end ThreePlane.Exchange
