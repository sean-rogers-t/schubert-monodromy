module

public import ThreeGlobal.RankObstructionPosition

/-!
# Matrices for the two disjoint subquotients

The chosen section of the first summand has image in the first
support. The quotient map kills both the common subobject and the
second support. The maps are only required to intertwine on the
appropriate subquotients.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

theorem split_vertex {m : ℕ}
    (U V Z : Submodule L (Fin m → L)) (h : U ⊓ V ≤ Z) :
    ∃ (d : ℕ) (i : Matrix (Fin m) (Fin d) L) (q : Matrix (Fin d) (Fin m) L),
      (∀ z, i *ᵥ z ∈ U) ∧ (∀ z, q *ᵥ (i *ᵥ z) = z) ∧
      (∀ z ∈ V, q *ᵥ z = 0) ∧ (∀ z ∈ U, z - i *ᵥ (q *ᵥ z) ∈ Z) := by
  let f := V.mkQ.comp U.subtype
  let e := (finBasis L f.range).equivFun
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let i := U.subtype.comp (r.comp e.symm.toLinearMap)
  let q := e.toLinearMap.comp (l.comp V.mkQ)
  have rr (x : f.range) : f (r x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hr x)
  have ll (x : f.range) : l x.val = x := DFunLike.congr_fun hl x
  refine ⟨_,i.toMatrix',q.toMatrix',?_,?_,?_,?_⟩
  · intro z
    rw [LinearMap.toMatrix'_mulVec]
    exact (r (e.symm z)).prop
  · intro z
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    change e (l (f (r (e.symm z)))) = z
    rw [rr,ll,e.apply_symm_apply]
  · intro z hz
    rw [LinearMap.toMatrix'_mulVec]
    have hz' : V.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hz
    change e (l (V.mkQ z)) = 0
    rw [hz',map_zero,map_zero]
  intro z hz
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  refine h ⟨U.sub_mem hz (r (e.symm (q z))).prop,?_⟩
  apply (Submodule.Quotient.mk_eq_zero V).mp
  change V.mkQ (_ - _) = 0
  rw [map_sub,sub_eq_zero]
  let u : U := ⟨z,hz⟩
  change V.mkQ z = f (r (e.symm (e (l (f.rangeRestrict u).val))))
  rw [ll,e.symm_apply_apply,rr]
  rfl

structure Piece (M : Family a L) (A B I : Subspaces a L) (P : Family b L) where
  i : VertexMaps b a L
  q : VertexMaps a b L
  land : ∀ v z, i v *ᵥ z ∈ A v
  back : ∀ v z, q v *ᵥ (i v *ᵥ z) = z
  kill : ∀ v z, z ∈ (I ⊔ B) v → q v *ᵥ z = 0
  rest : ∀ v z, z ∈ A v → z - i v *ᵥ (q v *ᵥ z) ∈ I v
  inc : MapMod P M ⊤ I i
  proj : ∀ e x, x ∈ (A ⊔ B) (armSource e) →
    q (armTarget e) *ᵥ (M e *ᵥ x) = P e *ᵥ (q (armSource e) *ᵥ x)

namespace Position

variable {p q : Support M} (h : Position p q A B I)
include h

theorem piece_exists :
    ∃ (b : ArmVertex ι n → ℕ) (P : Family b L), Live b ∧ Nonempty (Piece M A B I P) := by
  choose b i f land back kill rest using
    fun v => split_vertex (A v) ((I ⊔ B) v) (I v) (h.intersection v)
  let P : Family b L := fun e => f (armTarget e) * M e * i (armSource e)
  have g := h.first.upper.1.keep
  have r := h.second.upper.1.keep
  have hi := h.largest.left.1.keep
  have k (v z) (hz : z ∈ I v) : f v *ᵥ z = 0 :=
    kill _ _ (Submodule.mem_sup_left hz)
  refine ⟨b,P,?_,⟨⟨i,f,land,back,kill,rest,?_,?_⟩⟩⟩
  · by_contra hn
    apply h.outside
    intro v z hz
    have e : f v *ᵥ z = 0 := by
      funext j
      exact False.elim (hn ⟨v,Nat.zero_lt_of_lt j.isLt⟩)
    simpa only [e,mulVec_zero,sub_zero] using rest v z hz
  · intro e x _
    have a := rest _ _ (g e _ (land _ x))
    unfold P
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simpa only [neg_sub] using (I _).neg_mem a
  intro e x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have a := k _ _ (hi e _ (rest _ y hy))
  rw [mulVec_add,mulVec_add,mulVec_add,kill _ _ (Submodule.mem_sup_right hz),
    kill _ _ (Submodule.mem_sup_right (r e _ hz)),add_zero,add_zero]
  rw [mulVec_sub,mulVec_sub,sub_eq_zero] at a
  unfold P
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,a]

end Position

end ThreePlane.Exchange.Obstruction
