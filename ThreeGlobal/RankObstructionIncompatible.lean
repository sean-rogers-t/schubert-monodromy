module

public import ThreeGlobal.RankObstructionConstant
public import ThreeGlobal.RankObstructionVelocityPair

/-!
# Incompatibility of mutually disjoint supports on a general star

For each system of marked stable dimensions take its smallest
support. If each support has none of the other system's marks,
the two projected summands violate the star obstruction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

open Cardinal

variable {K : Type} [Field K] [Algebra K L] [CharZero K]
  [IsAlgClosed K] [IsAlgClosed L] [Fintype ι] {p q : Support M}

omit [IsAlgClosed K] [IsAlgClosed L] in
theorem Position.perp (d : Position p q A B I) (hi : AlgebraicIndependent K (values M))
    {P : Family b L} {Q : Family c L} (g : Piece M A B I P) (h : Piece M B A I Q) :
    Perp P Q := by
  rw [perp_iff]
  refine ⟨fun X e => ?_,d.solve hi g h⟩
  exact d.separate g h (AlgEquiv.refl : L ≃ₐ[K] L) e

theorem incompatible (big : ℵ₀ ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (hp : p.ExcludesConstants K) (hq : q.ExcludesConstants K)
    (u : p.Least A) (v : q.Least B) (l : p.Lower B) (r : q.Lower A) : False := by
  obtain ⟨I,t⟩ := Support.largest_exists p q
  let d : Position p q A B I := ⟨u,v,l,r,t⟩
  obtain ⟨a,P,ha,⟨g⟩⟩ := d.piece_exists
  obtain ⟨b,Q,hb,⟨h⟩⟩ := d.symm.piece_exists
  exact d.no_visible g h K (star_obstruction big ha hb (d.nonconstant g hp)
    (d.symm.nonconstant h hq) (d.perp hi g h) (d.symm.perp hi h g))

end ThreePlane.Exchange.Obstruction
