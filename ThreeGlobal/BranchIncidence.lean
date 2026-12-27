module

public import ThreeGlobal.BranchIncidenceKernel

/-!
# The intrinsic rank divisor

The equations of the diagonal pair at a collision are precisely the
equations vanishing on *all* pairs carrying an intertwiner of the
specified vertex ranks, over arbitrary field extensions. Hence this
prime divisor depends only on the dimensions and displacement.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block

variable {K E L F ι : Type} [Field K] [Field E] [Field L] [Field F]
    [Algebra K E] [Algebra K L] [Algebra K F]
    {n : ℕ} {h z : ArmVertex ι n → ℕ} {b : VectorZ ι n}

/-- Vanishing ideal of the image of the rank incidence in the pair of arrow spaces. -/
def incidenceIdeal (K : Type) [Field K] (h z : ArmVertex ι n → ℕ) (b : VectorZ ι n) :
    Ideal (MvPolynomial (Index h ⊕ Index z) K) :=
  ⨅ (F : Type) (_ : Field F) (_ : Algebra K F) (P : Family h F) (Q : Family z F)
    (N : VertexMaps h z F) (_ : Intertwines P Q N) (_ : ∀ v, ((N v).rank : ℤ) = b v),
    entryIdeal K (Sum.elim (values P) (values Q))

namespace Incidence

variable {H : Family h E} {Z : Family z E} {M : VertexMaps h z E}

theorem le_pair (K : Type) [Field K] [Algebra K E] (hm : Intertwines H Z M)
    (rm : ∀ v, ((M v).rank : ℤ) = b v) :
    incidenceIdeal K h z b ≤ entryIdeal K (Sum.elim (values H) (values Z)) :=
  iInf_le_of_le E (iInf_le_of_le (inferInstance : Field E)
    (iInf_le_of_le (inferInstance : Algebra K E) (iInf_le_of_le H
      (iInf_le_of_le Z (iInf_le_of_le M (iInf_le_of_le hm (iInf_le _ rm)))))))

theorem extend_intertwiner (i : E →ₐ[K] F) (hm : Intertwines H Z M) :
    Intertwines (fun e => (H e).map i.toRingHom) (fun e => (Z e).map i.toRingHom)
      (fun v => (M v).map i.toRingHom) := by
  intro e
  rw [← Matrix.map_mul,← Matrix.map_mul,hm]

theorem rank_map (i : E →ₐ[K] F) {m d : ℕ} (X : Matrix (Fin m) (Fin d) E) :
    (X.map i.toRingHom).rank = X.rank := by
  have rank := ThreePlane.Bridge.fieldImage_finrank i X.mulVecLin.range
  change finrank F ↥(Pair.extend i.toRingHom X.mulVecLin.range) = _ at rank
  rw [extend_range,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin] at rank
  exact rank

theorem kernel_le_over [Fintype ι] {U : Family h L} {W : Family z L}
    (ind : AlgebraicIndependent K (Sum.elim (values U) (values W)))
    (perp : Perp U W) (ht : (entryIdeal K (Sum.elim (values H) (values Z))).height ≤ 1)
    (ne : M ≠ 0) (hm : Intertwines H Z M) {P : Family h F} {Q : Family z F}
    {N : VertexMaps h z F} (hn : Intertwines P Q N) (rk : ∀ v, (M v).rank = (N v).rank) :
    entryIdeal K (Sum.elim (values H) (values Z)) ≤
      entryIdeal K (Sum.elim (values P) (values Q)) := by
  obtain ⟨T,_,_,_,i,j,_⟩ := common_overfield K E F
  have ei := (entryIdeal_map (Sum.elim (values H) (values Z)) i).symm
  have ej := (entryIdeal_map (Sum.elim (values P) (values Q)) j).symm
  rw [← show ⇑i.toRingHom = ⇑i from rfl,tuple_map] at ei
  rw [← show ⇑j.toRingHom = ⇑j from rfl,tuple_map] at ej
  rw [ei,ej]
  rw [ei] at ht
  refine kernel_le ind perp ht ?_ (extend_intertwiner i hm) (extend_intertwiner j hn) ?_
  · intro e
    apply ne
    funext v
    apply Matrix.map_injective i.injective
    change (M v).map i = (0 : Matrix _ _ E).map i
    rw [Matrix.map_zero _ (map_zero _)]
    exact congrFun e v
  intro v
  rw [rank_map,rank_map,rk]

end Incidence

variable [Fintype ι]

theorem RankDivisor.ideal_eq {U : Family h L} {W : Family z L}
    {H : Family h E} {Z : Family z E} (d : RankDivisor K H Z b)
    (ind : AlgebraicIndependent K (Sum.elim (values U) (values W))) (perp : Perp U W) :
    entryIdeal K (Sum.elim (values H) (values Z)) = incidenceIdeal K h z b := by
  obtain ⟨M,ne,hm,rm,_⟩ := d.line
  refine le_antisymm ?_ (Incidence.le_pair K hm rm)
  unfold incidenceIdeal
  refine le_iInf fun T => le_iInf fun _ => le_iInf fun _ => le_iInf fun P =>
    le_iInf fun Q => le_iInf fun N => le_iInf fun hn => le_iInf fun rn => ?_
  exact Incidence.kernel_le_over ind perp d.height.le ne hm hn
    (fun v => Int.ofNat_inj.mp ((rm v).trans (rn v).symm))

namespace Duo

variable {r : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {R : Type} [CommRing R] [Algebra K R] {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber ar r}
    [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

theorem rank_incidence (d : Duo f j ρ X) (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    let P := fun v => (d.U v).map ρ
    let b := shift X.val (action K ar r f X).val
    d.g.DivisorAt P a b ∧
      entryIdeal K (d.g.labels P a) = incidenceIdeal K d.g.inside d.g.outside b := by
  have h := d.rank_divisor q moved hj i x ex ey ht
  have hr := (rk_nonneg _).trans_eq X.property.2
  have hx : preserved ar (d.g.evalAt d.U j) := d.first.symm ▸ X.property.1
  exact ⟨h,h.divisor.ideal_eq (d.g.free_labels q hr hx) (d.g.perp_generic q hr hx)⟩

end Duo

end ThreePlane.Exchange.Branch
