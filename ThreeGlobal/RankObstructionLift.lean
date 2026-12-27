module

public import ThreeGlobal.RankObstructionTwist
public import ThreeGlobal.RankObstructionVisible

/-!
# Maps out of the supported quotient

A nonzero map out of the first summand would cross from a marked
quotient to an unmarked subobject, even after transporting the
target by an arbitrary automorphism over the constants.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {P : Family b L} {Q : Family c L} {K : Type} [Field K] [Algebra K L]

theorem MapMod.precomp {Y : VertexMaps c a L} {X : VertexMaps b c L}
    (h : MapMod Q M ⊤ I Y) (e : Intertwines P Q X) :
    MapMod P M ⊤ I (fun v => Y v * X v) := by
  intro t u _
  rw [← mulVec_mulVec,← mulVec_mulVec, mulVec_mulVec u (X _) (P _),e t,← mulVec_mulVec]
  exact h t _ Submodule.mem_top

theorem Piece.lift {V : Family c L} {Y : VertexMaps b c L} {T : Subspaces c L}
    (g : Piece M A B I P) (h : MapMod P V ⊤ T Y) :
    MapMod M V A T (fun v => Y v * g.q v) := by
  intro t x hx
  rw [← mulVec_mulVec,← mulVec_mulVec,g.proj t _ (Submodule.mem_sup_left hx)]
  exact h t _ Submodule.mem_top

namespace Piece

variable (h : Piece M A B I P)

theorem detect (v z) (hz : h.i v *ᵥ z ∈ I v) : z = 0 :=
  (h.back v z).symm.trans (h.kill _ _ (Submodule.mem_sup_left hz))

theorem shifted_detect (σ : L ≃ₐ[K] L) (v z)
    (hz : twistMap σ h.i v *ᵥ z ∈ shift σ I v) : z = 0 := by
  have eq : σ.symm ∘ ((h.i v).map σ *ᵥ z) ∈ I v :=
    (ThreePlane.Frame.mem_conjugatePlane _ _ _).mp hz
  rw [back_vec] at eq
  have e := h.detect _ _ eq
  funext j
  apply σ.symm.injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun e j

theorem shifted_lands (σ : L ≃ₐ[K] L) (v z) :
    twistMap σ h.i v *ᵥ z ∈ shift σ (I ⊔ A) v := by
  apply (ThreePlane.Frame.mem_conjugatePlane _ _ _).mpr
  change σ.symm ∘ ((h.i v).map σ *ᵥ z) ∈ (I ⊔ A) v
  rw [back_vec]
  exact Submodule.mem_sup_right (h.land _ _)

end Piece

theorem Position.separate {p q : Support M} (d : Position p q A B I)
    (g : Piece M A B I P) (h : Piece M B A I Q) (σ : L ≃ₐ[K] L)
    {X : VertexMaps b c L} (e : Intertwines P (twist σ Q) X) : X = 0 := by
  have s := d.largest.left.sup d.inFirst
  have u := (s.2.sub bot_le le_rfl : Quiet p.w p.mark M I (I ⊔ B))
  let R := fun v => twistMap σ h.i v * X v * g.q v
  have f : MapMod M (twist σ M) (A ⊔ B) (shift σ I) R := by
    intro j x hx
    unfold R
    rw [← mulVec_mulVec,← mulVec_mulVec,g.proj j _ hx]
    have t := ((h.inc.twisted σ).precomp e) j (g.q (armSource j) *ᵥ x) Submodule.mem_top
    simpa only [← mulVec_mulVec] using t
  have z : MapMod.push R (shift σ I) (A ⊔ B) ≤ shift σ (I ⊔ B) := by
    refine MapMod.push_le (shift_mono σ le_sup_left) ?_
    intro v x _
    unfold R
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact h.shifted_lands σ _ _
  have sink : B ≤ MapMod.pull R (A ⊔ B) (shift σ I) := by
    refine MapMod.le_pull le_sup_right ?_
    intro v x hx
    unfold R
    rw [← mulVec_mulVec,g.kill _ _ (Submodule.mem_sup_right hx),mulVec_zero]
    exact Submodule.zero_mem _
  have cp := d.largest.left.1.shifted σ
  have cq := d.largest.right.1.shifted σ
  have tp := p.semi.twisted σ
  have tq := q.semi.twisted σ
  have vanish := d.joint (MapMod.pull R (A ⊔ B) (shift σ I))
    (d.left.shrink (f.weight p.semi tp d.left.1 cp).1 MapMod.pull_le
      ((f.intervals p.semi tp d.left.1 cp).backward ((u.shifted le_sup_left σ).sub le_rfl z)))
    (d.second.extend (f.weight q.semi tq d.right.1 cq).1 sink)
  funext v
  apply Matrix.mulVec_injective
  funext x
  rw [Pi.zero_apply,zero_mulVec]
  apply h.shifted_detect σ v
  have t := (vanish v (Submodule.mem_sup_left (g.land v x))).2
  change R v *ᵥ (g.i v *ᵥ x) ∈ shift σ I v at t
  unfold R at t
  rw [← mulVec_mulVec,g.back,← mulVec_mulVec] at t
  exact t

theorem Position.no_visible {p q : Support M} (d : Position p q A B I)
    (g : Piece M A B I P) (h : Piece M B A I Q) (K : Type) [Field K] [Algebra K L] :
    ¬Visible K P Q :=
  fun ⟨σ,_,hx,ne⟩ => ne (d.separate g h σ hx)

end ThreePlane.Exchange.Obstruction
