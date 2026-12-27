module

public import ThreeGlobal.BranchLabelTransfer
public import ThreeGlobal.BranchForgetLabel

/-!
# An exposed diagonal label forces a vertical inertia element
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch Block Obstruction ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin

variable [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [Fintype ι]

theorem label_moves {I : Type} [Fintype I] {y : I → L}
    (hi : AlgebraicIndependent K y) {z : L} (alg : IsAlgebraic (coordField K y) z)
    {f : L ≃ₐ[K] L} (fix : ∀ i, f (y i) = y i) (ne : f z ≠ z) :
    ∃ σ ∈ inertia K y, σ z ≠ z := by
  let F := coordField K y
  have he : f.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    exact fix i
  let τ : L ≃ₐ[F] L := AlgEquiv.ofCommutes f.toRingEquiv (fun x => DFunLike.congr_fun he x)
  obtain ⟨σ,hs,hu⟩ := interpolate hi {z} (Set.finite_singleton z)
    (by rintro _ rfl; exact IntermediateField.isAlgebraic_adjoin_iff.mp alg) τ
  by_contra! bad
  apply ne
  change τ z = _
  rw [← hu z (Set.mem_singleton _)]
  clear hu
  induction hs using Subgroup.closure_induction with
  | mem g hg => exact bad g hg
  | one => rfl
  | mul a b _ _ ha hb => exact (congrArg a hb).trans ha
  | inv a _ ha => exact a.injective ((a.apply_symm_apply z).trans ha.symm)

variable (g : PacketChart K t) {ar : ι → Arrows n L}
    {X : g.Graphs L} {T : Fiber ar t} {P : Fiber ar r}

theorem exposed_inertia (q : Problem K ar t) (p : Problem K ar r)
    (hx : g.packet X = T.val)
    {A : Subspaces g.inside L} {B : Subspaces g.outside L}
    (a : keeps (g.restriction X ar) A) (b : keeps (g.quotient X ar) B)
    {z : L} (hz : IsAlgebraic (coordField K (g.labels X ar)) z)
    (e : Chart.Exposed K (g.restriction X ar) (g.quotient X ar) A B z)
    (label : ∀ f : fixing K ar, action K ar t f T = T → action K ar r f P = P → f.val z = z)
    {f : fixing K ar} (fix : action K ar t f T = T) (ne : f.val z ≠ z) :
    ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P := by
  have ht : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have hr : 0 ≤ t := by rw [← T.property.2]; exact rk_nonneg _
  have hi := g.free_labels q hr ht
  obtain ⟨σ,hσ,ns⟩ := label_moves hi hz (f := f.val) (by
    rw [← g.labels_eq]
    exact fun i => g.fixed_at_mark hx fix _) ne
  obtain ⟨C,D,hc,perp⟩ := Chart.inertia_perp hi a b (g.perp_generic q hr ht) e hz hσ ns
  exact g.labeled_inertia q p hx P z hz label hc ns perp

end PacketChart

end ThreePlane.Exchange
