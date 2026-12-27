module

public import ThreeGlobal.RankObstructionNewMutual

/-!
# The dual obstruction on the original inward arrows

The dual kernel is an image on the original quotient block. We need a
largest quiet subobject in place of the smallest active support. Taking
the largest common lower object for two copies of one system suffices.
The disjointness argument uses only the joint minimality in Position.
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

structure ImageTest (M : Family a L) where
  weight : Weight ι n
  semi : Semistable weight M
  diff : Gradient weight M
  data : Observation diff
  image : VectorZ ι n
  restrict : ∀ I, keeps M I → Fixed M I →
    (∀ T, keeps M T → ranks T = image → T ≤ I) →
    weight (ranks I) = 0 ∧ data.OnFirst (ranks I)

namespace ImageTest

def Descends (p : ImageTest M) (r : VectorZ ι n) : Prop :=
  p.weight r = 0 ∧ p.data.OnLast r

variable [Fintype ι] [CharZero K] {p q : ImageTest M}

theorem crossed (hi : AlgebraicIndependent K (values M))
    (h : p.Descends q.image) (u : let s := p.diff.support hi p.semi
      Support.Largest s s A) :
    (q.diff.support hi q.semi).Upper A := by
  obtain ⟨z,l⟩ := q.restrict A u.left.1.keep (fun _ v => u.vanish v) (by
    intro T ht r
    have t : Cut p.weight M T := ⟨ht,r ▸ h.1⟩
    have quiet : (p.diff.support hi p.semi).Lower T :=
      ⟨t,p.data.lower p.semi t (by rw [r]; exact h.2)⟩
    exact u.greatest T quiet quiet)
  have a : Cut q.weight M A := ⟨u.left.1.keep,z⟩
  exact ⟨a,q.data.upper q.semi a l⟩

theorem mutual_impossible [IsAlgClosed K] [IsAlgClosed L]
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (h : p.Descends q.image) (k : q.Descends p.image) : False := by
  let P := p.diff.support hi p.semi
  let Q := q.diff.support hi q.semi
  obtain ⟨A,u⟩ := Support.largest_exists P P
  obtain ⟨B,v⟩ := Support.largest_exists Q Q
  exact incompatible big hi (p := P) (q := Q)
    (p.diff.moving big hi p.semi).excludes (q.diff.moving big hi q.semi).excludes
    (crossed hi k v) (crossed hi h u) u.left v.left

end ImageTest

/-- Use the same side for all comparisons. In either orientation
the index of a test is the displacement of the moving pair. -/
def SideTest (M : Family a L) : Bool → Type 1
  | false => RankTest M
  | true => ImageTest M

namespace SideTest

def slot (a : ArmVertex ι n → ℕ) (rev : Bool) (d : VectorZ ι n) : VectorZ ι n :=
  if rev then d else asInt a - d

def key : {rev : Bool} → SideTest M rev → VectorZ ι n
  | false, p => RankTest.kernel p
  | true, p => ImageTest.image p

def Descends : {rev : Bool} → SideTest M rev → VectorZ ι n → Prop
  | false, p => RankTest.Descends p
  | true, p => ImageTest.Descends p

theorem mutual_impossible [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {rev : Bool} {p q : SideTest M rev}
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (h : p.Descends q.key) (k : q.Descends p.key) : False := by
  cases rev with
  | false => exact RankTest.mutual_impossible (p := p) (q := q) big hi h k
  | true => exact ImageTest.mutual_impossible (p := p) (q := q) big hi h k

end SideTest

end ThreePlane.Exchange.Obstruction
