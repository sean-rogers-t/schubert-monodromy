module

public import ThreeGlobal.RankObstructionImage
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Passing to a Schur image

Over an algebraically closed field each nonzero family has a Schur
endomorphism image. The argument works with the vertices separately.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

private theorem factor {k : ℕ} (X : Matrix (Fin k) (Fin k) L) :
    ∃ (i r : Matrix (Fin k) (Fin (finrank L X.mulVecLin.range)) L)
      (q l : Matrix (Fin (finrank L X.mulVecLin.range)) (Fin k) L),
      l * i = 1 ∧ q * r = 1 ∧ i * q = X := by
  let f := X.mulVecLin
  let e := (finBasis L f.range).equivFun
  let i := f.range.subtype.comp e.symm.toLinearMap
  let q := e.toLinearMap.comp f.rangeRestrict
  have hi : Function.Injective i := f.range.subtype_injective.comp e.symm.injective
  have hq : q.range = ⊤ := by
    unfold q
    rw [ LinearMap.range_comp_of_range_eq_top _ f.range_rangeRestrict,
      e.range]
  obtain ⟨l,hl⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective hq
  refine ⟨i.toMatrix', r.toMatrix', q.toMatrix', l.toMatrix', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]
  apply Matrix.mulVecLin_injective
  rw [← LinearMap.toMatrix'_comp, LinearMap.mulVecLin_toMatrix']
  exact LinearMap.ext fun x => by
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl

private theorem realize {M : Family a L} {X : VertexMaps a a L} (h : Intertwines M M X) :
    ∃ P : Family (fun v => finrank L (X v).mulVecLin.range) L, Nonempty (Image M P) := by
  choose i r q l hl hr hx using fun v => factor (X v)
  let P : Family (fun v => finrank L (X v).mulVecLin.range) L :=
    fun e => l (armTarget e) * M e * i (armSource e)
  have hcomm (e : ArmArrow ι n) :
      i (armTarget e) * q (armTarget e) * M e = M e * (i (armSource e) * q (armSource e)) := by
    rw [hx, hx, h e]
  have hi (e : ArmArrow ι n) :
      M e * i (armSource e) = i (armTarget e) * (q (armTarget e) * M e * r (armSource e)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
      Matrix.mul_assoc, hr, Matrix.mul_one]
  have hp (e) : P e = q (armTarget e) * M e * r (armSource e) := by
    dsimp only [P]
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  refine ⟨P, ⟨⟨i,q,l,r,fun e => ?_,fun e => ?_,hl,hr⟩⟩⟩
  · rw [hp, ← hi]
  dsimp only [P]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hl, Matrix.one_mul]

variable [IsAlgClosed L] [Fintype ι]

private theorem shrink {M : Family a L} (ha : Live a) (ns : ¬Schur M) :
    ∃ (b : ArmVertex ι n → ℕ) (P : Family b L),
      Live b ∧ Nonempty (Image M P) ∧ (∑ v, b v) < ∑ v, a v := by
  obtain ⟨v,hv⟩ := ha
  have : Nonempty (Fin (a v)) := ⟨⟨0,hv⟩⟩
  unfold Schur at ns
  push Not at ns
  obtain ⟨X,hX,nsc⟩ := ns
  let f := (X v).mulVecLin
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ (minpoly.degree_pos (IsIntegral.of_finite L f)).ne'
  obtain ⟨z,hz⟩ := (Module.End.hasEigenvalue_of_isRoot ht).exists_hasEigenvector
  let Y : VertexMaps a a L := X - t • 1
  have hy : Intertwines M M Y := by
    rw [← delta_zero]
    exact (LinearMap.ker (delta M M)).sub_mem (delta_zero.mpr hX)
      (delta_zero.mpr ((Intertwines.id M).smul t))
  have ny : Y ≠ 0 := sub_ne_zero.mpr (nsc t)
  have bad : ¬Function.Injective (Y v).mulVecLin := by
    intro inj
    apply hz.2
    apply inj
    rw [map_zero]
    change (X v - t • 1) *ᵥ z = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact hz.apply_eq_smul
  obtain ⟨P,hi⟩ := realize hy
  refine ⟨_,P,?_,hi,Finset.sum_lt_sum (fun u _ => ?_) ⟨v,Finset.mem_univ v,?_⟩⟩
  · by_contra hn
    apply ny
    funext u
    have hu : finrank L (Y u).mulVecLin.range = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hn ⟨u,h⟩)
    apply Matrix.mulVecLin_injective
    rw [Pi.zero_apply, Matrix.mulVecLin_zero]
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hu)
  · simpa only [finrank_pi, Fintype.card_fin] using (Y u).mulVecLin.finrank_range_le
  · have lt : (Y v).mulVecLin.range < ⊤ := lt_top_iff_ne_top.mpr (by
      rwa [Ne, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective])
    simpa only [finrank_top, finrank_pi, Fintype.card_fin] using
      Submodule.finrank_lt_finrank_of_lt lt

theorem schur_image (M : Family a L) (ha : Live a) :
    ∃ (b : ArmVertex ι n → ℕ) (P : Family b L), Live b ∧ Nonempty (Image M P) ∧ Schur P := by
  classical
  have h : ∃ k : ℕ, ∃ (b : ArmVertex ι n → ℕ) (P : Family b L),
      Live b ∧ Nonempty (Image M P) ∧ (∑ v, b v) = k := ⟨_,a,M,ha,⟨Image.refl M⟩,rfl⟩
  obtain ⟨b,P,hb,⟨i⟩,ht⟩ := Nat.find_spec h
  refine ⟨b,P,hb,⟨i⟩,?_⟩
  by_contra hn
  obtain ⟨c,Q,hc,⟨j⟩,hlt⟩ := shrink hb hn
  exact (not_le.mpr (hlt.trans_eq ht)) (Nat.find_min' h ⟨c,Q,hc,⟨i.trans j⟩,rfl⟩)

end ThreePlane.Exchange.Obstruction
