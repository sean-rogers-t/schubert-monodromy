module

public import ThreeGlobal.RankObstructionNewQuiet

/-!
# Mutual descent is impossible

Each invariant has a specified rank for the kernels in its incidence.
Its quotient rule applies to an infinitesimally rigid subobject lying
inside every kernel of that rank. The rule and descent on the opposite
kernel force the disjoint supports excluded by the star obstruction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

variable {W Z : Family a L} {X Y : VertexMaps a a L}

variable {H R : Subspaces a L} {F : Family a L}

def Fixed (M : Family a L) (A : Subspaces a L) : Prop :=
  ∀ X : VertexMaps a a L, MapMod M M A A X → Restricts A A X

structure RankTest (M : Family a L) where
  weight : Weight ι n
  semi : Semistable weight M
  diff : Gradient weight M
  data : Observation diff
  kernel : VectorZ ι n
  quotient : ∀ I, keeps M I → Fixed M I →
    (∀ T, keeps M T → ranks T = kernel → I ≤ T) →
    weight (ranks I) = 0 ∧ data.OnLast (ranks I)

namespace RankTest

def Descends (p : RankTest M) (r : VectorZ ι n) : Prop :=
  p.weight r = 0 ∧ p.data.OnFirst r

variable [Fintype ι] [CharZero K]
    {p q : RankTest M}

theorem crossed (hi : AlgebraicIndependent K (values M))
    (h : p.Descends q.kernel) (u : (p.diff.support hi p.semi).Least A) :
    (q.diff.support hi q.semi).Lower A := by
  obtain ⟨z,l⟩ := q.quotient A u.upper.1.keep (fun _ v => u.rigid v) (by
    intro T ht r
    have t : Cut p.weight M T := ⟨ht,r ▸ h.1⟩
    exact u.least T ⟨t,p.data.upper p.semi t (by rw [r]; exact h.2)⟩)
  have a : Cut q.weight M A := ⟨u.upper.1.keep,z⟩
  exact ⟨a,q.data.lower q.semi a l⟩

theorem mutual_impossible [IsAlgClosed K] [IsAlgClosed L]
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (h : p.Descends q.kernel) (k : q.Descends p.kernel) : False := by
  obtain ⟨A,u⟩ := (p.diff.support hi p.semi).least_exists
  obtain ⟨B,v⟩ := (q.diff.support hi q.semi).least_exists
  exact disjoint_impossible big hi (p.diff.moving big hi p.semi) (q.diff.moving big hi q.semi)
    u v (crossed hi k v) (crossed hi h u)

end RankTest

end ThreePlane.Exchange.Obstruction
