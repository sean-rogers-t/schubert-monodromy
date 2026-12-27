module

public import ThreeGlobal.RankObstructionRoot
public import ThreeGlobal.RankObstructionGeneric
public import ThreeGlobal.RankObstructionSum
public import ThreeGlobal.RankObstructionVisible

/-!
# Mutual perpendicularity on a star

If two mutually perpendicular families have no nonzero endomorphism
image defined over the constants, then a conjugate of either one
admits a nonzero morphism from the other. The field is taken large
enough to choose fresh finite lists of parameters.

The largest stage of the argument uses independent sums in the
common multiple of two isotropic dimension vectors. Only one
nonzero block of a morphism between the sums is needed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Cardinal

variable {K : Type} [Field K] [Algebra K L] {M : Family a L} {N : Family b L}

def NonconstantImages (K : Type) [Field K] [Algebra K L] (M : Family a L) : Prop :=
  ∀ {p : ArmVertex ι n → ℕ} {P : Family p L}, Image M P → Live p → ¬Defined K P

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem common_multiple (big : ℵ₀ ≤ Algebra.trdeg K L)
    (ha : Live a) (hb : Live b) (sm : Schur M) (sn : Schur N)
    (ma : General K M) (nb : General K N)
    (qa : euler (asInt a) (asInt a) = 0) (qb : euler (asInt b) (asInt b) = 0)
    (eq : b none • a = a none • b) : Visible K M N := by
  obtain ⟨U,gu,hu⟩ := direct_sums big ha sm qa ma (b none)
  obtain ⟨V,gv,hv⟩ := direct_sums big hb sn qb nb (a none)
  have live : Live (multiple (b none) a) := ⟨none,Nat.mul_pos
    (Nat.zero_lt_of_lt (hb.center qb.le)) (Nat.zero_lt_of_lt (ha.center qa.le))⟩
  have dim : multiple (b none) a = multiple (a none) b := by rw [multiple_eq,multiple_eq,eq]
  obtain ⟨i,j,h⟩ := (visible_of_equal_dims dim live gu gv).summand
  obtain ⟨g,σ,hσ⟩ := hu i
  obtain ⟨f,τ,hτ⟩ := hv j
  rw [← hσ,← hτ] at h
  exact h.of_twisted.of_rebased

variable [IsAlgClosed K]

theorem NonconstantImages.nonrigid (h : NonconstantImages K M) (big : ℵ₀ ≤ Algebra.trdeg K L) :
    AllNonrigid M :=
  fun i l r => h i l (defined_of_rigid big r)

/-- A pair of disjoint families of nonconstant factors cannot be
perpendicular in both directions. -/
theorem star_obstruction (big : ℵ₀ ≤ Algebra.trdeg K L)
    (ha : Live a) (hb : Live b) (hm : NonconstantImages K M) (hn : NonconstantImages K N)
    (mn : Perp M N) (nm : Perp N M) :
    ∃ (σ : L ≃ₐ[K] L) (X : VertexMaps a b L), Intertwines M (twist σ N) X ∧ X ≠ 0 := by
  obtain ⟨p,q,P,Q,hp,hq,⟨i⟩,⟨j⟩,sp,sq,_,_,pp,qq,eq⟩ :=
    schur_ray ha hb (hm.nonrigid big) (hn.nonrigid big) mn nm
  have gp := sp.general big hp pp (hm i hp)
  have gq := sq.general big hq qq (hn j hq)
  exact ((common_multiple big hp hq sp sq gp gq pp qq eq).from_image i).into_image j

end ThreePlane.Exchange.Obstruction
