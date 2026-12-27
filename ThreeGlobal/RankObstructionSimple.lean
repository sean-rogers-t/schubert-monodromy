module

public import ThreeGlobal.RankObstructionStaticSplit
public import ThreeGlobal.RankObstructionIncompatible

/-!
# Only active simple factors need to be tested for constancy

A constant interval either is simple or splits into two smaller
constant intervals with the prescribed weight zero. Extension
closure then removes all active simple factors.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {K : Type} [Field K] [Algebra K L]

def Support.Moving (p : Support M) (K : Type) [Field K] [Algebra K L] : Prop :=
  ∀ U V, Simple p.w M U V → ranks V - ranks U ∈ p.mark → ¬Static K M U V

variable [Fintype ι] [IsAlgClosed K] {p q : Support M}

private theorem length_eq (e : ranks A = ranks B) : length A = length B :=
  Finset.sum_congr rfl fun v _ => Nat.cast_injective (R := ℤ) (congrFun e v)

theorem Support.Moving.no_mark (h : p.Moving K) {A B : Subspaces a L} (u : Cut p.w M A) (v : Cut p.w M B)
    (l : A ≤ B) (s : Static K M A B) : Quiet p.w p.mark M A B := by
  classical
  by_cases e : A = B
  · subst B
    exact Quiet.self _
  by_cases g : ∀ I, Cut p.w M I → A ≤ I → I ≤ B → I = A ∨ I = B
  · intro U V lo hi c mark
    obtain a|a := g U c.low lo (c.lt.le.trans hi)
    · obtain b|b := g V c.high (lo.trans c.lt.le) hi
      · exact c.lt.not_ge (b.le.trans lo)
      subst U V
      exact h _ _ c mark s
    exact c.lt.not_ge (hi.trans a.ge)
  push Not at g
  obtain ⟨I,ci,ai,ib,ne,ne'⟩ := g
  obtain ⟨U,au,ub,cu,eq,left,right⟩ := s.split u ci ai ib
  have l₁ := length_strict ai (Ne.symm ne)
  have l₂ := length_strict ib ne'
  have le := length_eq eq
  exact (h.no_mark u cu au left).extend (h.no_mark cu v ub right) p.semi cu au ub
termination_by length B - length A
decreasing_by all_goals omega

theorem Support.Moving.excludes (h : p.Moving K) : p.ExcludesConstants K := by
  intro d P I Y i f k j c
  exact h.no_mark i j MapMod.le_push (static_of_defined (Represents.of_exact f k rfl) c)

theorem disjoint_impossible [CharZero K] [IsAlgClosed L]
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (hp : p.Moving K) (hq : q.Moving K)
    (u : p.Least A) (v : q.Least B) (l : p.Lower B) (r : q.Lower A) : False :=
  incompatible big hi hp.excludes hq.excludes u.upper v.upper l r

end ThreePlane.Exchange.Obstruction
