module

public import ThreeGlobal.RankObstructionPresent

/-!
# Splitting a family along a subrepresentation in vertex coordinates
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {P : Family b L}

structure Decomposition (P : Family b L) (a c : ArmVertex ι n → ℕ) where
  i : VertexMaps a b L
  p : VertexMaps b a L
  j : VertexMaps c b L
  q : VertexMaps b c L
  first : ∀ v, p v * i v = 1
  second : ∀ v, q v * j v = 1
  zero : ∀ v, q v * i v = 0
  total : ∀ v, i v * p v + j v * q v = 1
  lower : ∀ e, q (armTarget e) * P e * i (armSource e) = 0

theorem decompose {U : Subspaces b L} (h : keeps P U) :
    ∃ (a c : ArmVertex ι n → ℕ) (_ : Decomposition P a c), asInt a = ranks U := by
  choose a i l land li _ rest using fun v =>
    split_vertex (U v) ⊥ ⊥ inf_le_right
  choose c j q _ qj zero mod using fun v =>
    split_vertex ⊤ (U v) (U v) inf_le_right
  let p : VertexMaps b a L := fun v => l v * (1 - j v * q v)
  have inj (v z) : i v *ᵥ z = 0 → z = 0 := by
    intro hz
    rw [← li v z,hz,mulVec_zero]
  have img (v) : (i v).mulVecLin.range = U v := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact land v _
    intro z hz
    exact ⟨_,(sub_eq_zero.mp (show z - i v *ᵥ (l v *ᵥ z) = 0 from rest v z hz)).symm⟩
  have rank : asInt a = ranks U := by
    funext v
    have u : Function.Injective (i v).mulVecLin :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (inj v))
    have t := LinearMap.finrank_range_of_inj u
    rw [img,finrank_pi,Fintype.card_fin] at t
    exact congrArg Nat.cast t.symm
  refine ⟨a,c,⟨i,p,j,q,?_,?_,?_,?_,?_⟩,rank⟩
  · intro v
    apply Matrix.mulVec_injective
    funext x
    unfold p
    rw [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,
      zero _ _ (land _ x),mulVec_zero,sub_zero,li,one_mulVec]
  · intro v
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,qj,one_mulVec]
  · intro v
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,zero _ _ (land _ x),zero_mulVec]
  · intro v
    apply Matrix.mulVec_injective
    funext x
    unfold p
    have t := sub_eq_zero.mp (show _ = 0 from rest _ _ (mod v x Submodule.mem_top))
    rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,
      ← mulVec_mulVec,← t,sub_add_cancel]
  intro e
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,zero _ _ (h _ _ (land _ x)),zero_mulVec]

namespace Decomposition

variable (d : Decomposition P a c)

def sub : Family a L := fun e => d.p (armTarget e) * P e * d.i (armSource e)
def quot : Family c L := fun e => d.q (armTarget e) * P e * d.j (armSource e)

theorem inj (v z) (h : d.i v *ᵥ z = 0) : z = 0 := by
  simpa only [mulVec_mulVec,d.first,one_mulVec,mulVec_zero] using
    congrArg (fun t => d.p v *ᵥ t) h

theorem complementary (v x) :
    d.i v *ᵥ d.p v *ᵥ x + d.j v *ᵥ d.q v *ᵥ x = x := by
  rw [mulVec_mulVec,mulVec_mulVec,← add_mulVec,d.total,one_mulVec]

theorem inc : Intertwines d.sub P d.i := by
  intro e
  have t := congrArg (fun Z => Z * (P e * d.i (armSource e))) (d.total (armTarget e))
  rw [Matrix.add_mul, Matrix.mul_assoc (d.j _), ← Matrix.mul_assoc (d.q _),d.lower,
    Matrix.mul_zero,add_zero, Matrix.one_mul] at t
  rw [sub, Matrix.mul_assoc (d.p _),← Matrix.mul_assoc (d.i _),t]

theorem rem (e x) : ∃ z, d.j (armTarget e) *ᵥ (d.quot e *ᵥ x) -
    P e *ᵥ (d.j (armSource e) *ᵥ x) = d.i (armTarget e) *ᵥ z := by
  let y := P e *ᵥ (d.j (armSource e) *ᵥ x)
  refine ⟨-(d.p (armTarget e) *ᵥ y),?_⟩
  rw [quot,← mulVec_mulVec,← mulVec_mulVec,mulVec_neg,sub_eq_iff_eq_add]
  exact eq_neg_add_of_add_eq (d.complementary _ _)

end Decomposition

end ThreePlane.Exchange.Obstruction
