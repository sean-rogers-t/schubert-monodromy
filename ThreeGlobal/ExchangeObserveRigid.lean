module

public import ThreeGlobal.ExchangeObserveWitness
public import ThreeGlobal.ExchangeGaugeMark
import all ThreeGlobal.ExchangeLocalChart

/-!
# An infinitesimally rigid mark is free in every chart
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open ThreePlane.Cover Branch

theorem Fixed.no_hom (f : Fixed M I) (g : Chart K a (ranks I)) (x : g.Slot → L)
    (hm : g.outer x = M) (hs : ∀ v, (g.gauge v).plane (g.gr x v) = I v)
    (Y : VertexMaps (g.size true) (g.size false) L)
    (u : Intertwines (g.family x true) (g.family x false) Y) : Y = 0 := by
  subst M
  let U : VertexMaps a a L := fun v => g.push v * Y v * g.retract v
  have over (v) : g.project x v * U v * g.incl x v = Y v := by
    rw [show U v = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,g.project_push,
      Matrix.one_mul,Matrix.mul_assoc,g.retract_incl,Matrix.mul_one]
  have rel (b) : g.project x (armTarget b) * delta (g.outer x) (g.outer x) U b *
      g.incl x (armSource b) = 0 := by
    rw [delta_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (g.outer x b),g.incl_move,← Matrix.mul_assoc,over,
      ← Matrix.mul_assoc (g.project x _) (g.outer x b),g.project_move,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc (g.project x _),over,u b,sub_self]
  have test : MapMod (g.outer x) (g.outer x) I I U := by
    intro b t ht
    rw [← hs,← g.incl_range] at ht
    obtain ⟨z,rfl⟩ := ht
    rw [← hs,← g.project_kernel,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,
      mulVec_mulVec,mulVec_mulVec _ (g.outer x b),← sub_mulVec,← delta_apply,mulVec_mulVec,mulVec_mulVec,
      rel b,Matrix.zero_mulVec]
  funext v
  apply Matrix.mulVec_injective
  funext t
  have mem : g.incl x v *ᵥ t ∈ I v := by
    rw [← hs,← g.incl_range]
    exact ⟨t,rfl⟩
  have key := f U test v _ mem
  rw [← hs,← g.project_kernel,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,
    over] at key
  simpa only [Pi.zero_apply,Matrix.zero_mulVec] using key

/-- The point need not have been picked generally among the marks. -/
theorem Fixed.free [Fintype ι] (f : Fixed M I)
    (hi : AlgebraicIndependent K (values M)) : FreeMark K M I := by
  intro g x hm hs
  have pos : 0 ≤ ranks I := fun v => Int.natCast_nonneg _
  have inject : Function.Injective (delta (g.family x true) (g.family x false)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun Y u => f.no_hom g x hm hs Y (delta_zero.mp u)
  have bound : euler (ranks I) (asInt a - ranks I) ≤ 0 := by
    have e := finrank_delta (g.family x true) (g.family x false)
    rw [g.size_true pos,g.size_false pos] at e
    rw [e]
    exact sub_nonpos.mpr (Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective inject))
  have card : Cardinal.mk g.Slot ≤ Cardinal.mk (Block.Index a) := by
    have c := g.card_slot pos
    rw [Cardinal.mk_fintype,Cardinal.mk_fintype,Nat.cast_le]
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
    omega
  let F := coordField K x
  let y := fun i => (⟨values M i,g.coordField_le hm (fieldEntries K (values M) i).property⟩ : F)
  have hy : AlgebraicIndependent K y := AlgebraicIndependent.of_comp F.val hi
  have := fieldEntries_algebraic K x
  have ht : IsTranscendenceBasis K (fieldEntries K x) :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K _
      (card.trans hy.cardinalMk_le_trdeg)
  exact ht.1.map (f := F.val) F.val.injective.injOn

end ThreePlane.Exchange.Obstruction
