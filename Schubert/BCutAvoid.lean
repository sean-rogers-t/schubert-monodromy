module

public import Schubert.BCutLoss
public import Schubert.GenericRegularChange
public import Schubert.MarkedCover

@[expose] public section

/-! # No common solution of two designated pencil members

In any marked chart above the central member, every normalized coefficient
is nonzero and the new direction lies outside the sum of the solution
and the central input. Finite products transport both tests through all
row and column permutations.
-/

noncomputable section
namespace Schubert.BCut
open PenFlag Intrinsic FrameMap FrameInputs Global Reindex Module MvPolynomial
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

def direction (v : TgtIdx α β a → ℂ) (i : ι) : Ambient ℂ α β :=
  ((fun r => v (.inr (.inl (i,r)))), fun s => v (.inl (i,s)))

def Clean (i : ι) (x v : TgtIdx α β a → ℂ) : Prop :=
  ∀ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun j => Fintype.card β - a j))
    (z : SFrame ℂ α β a),
    forget z = rearrange ((tEquiv (a:=a)).symm x) p q →
      (∀ j, entries z j ≠ 0) ∧
      Reindex.rows ℂ p (direction v i) ∉ graph z ⊔ planes (forget z) i

private theorem one_chart [Fintype ι] (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (i : ι) (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun j => Fintype.card β - a j)) :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ (x v : TgtIdx α β a → ℂ), aeval (Sum.elim x v) R ≠ 0 →
        ∀ z : SFrame ℂ α β a, forget z = rearrange ((tEquiv (a:=a)).symm x) p q →
          (∀ j, entries z j ≠ 0) ∧
          Reindex.rows ℂ p (direction v i) ∉ graph z ⊔ planes (forget z) i := by
  obtain ⟨P,nP,first⟩ := marks_open cap total
  obtain ⟨Q,nQ,second⟩ := sum_open pos cap total i
  let f : TgtIdx α β a → Coeff α β a := Sum.inl ∘ permute (a:=a) p q
  let g (r : α ⊕ β) := pack α β a ⟨i, none, p r⟩
  let l : TgtIdx α β a ⊕ α ⊕ β → Coeff α β a := Sum.map (permute (a:=a) p q) g
  have hf : Function.Injective f := Sum.inl_injective.comp (Equiv.injective _)
  have hg : Function.Injective g := by
    intro r s h
    have he := (pack α β a).injective h
    simpa using he
  have hl : Function.Injective l := (Equiv.injective _).sumMap hg
  refine ⟨rename f P * rename l Q,mul_ne_zero ?_ ?_,?_⟩
  · exact fun e => nP (rename_injective f hf (e.trans (map_zero _).symm))
  · exact fun e => nQ (rename_injective l hl (e.trans (map_zero _).symm))
  intro x v hn z hz
  rw [map_mul,aeval_rename,aeval_rename] at hn
  have eq : values z = x ∘ permute (a:=a) p q := by
    rw [values,hz,permute_target,LinearEquiv.apply_symm_apply]
  refine ⟨first z (by rw [eq]; exact left_ne_zero_of_mul hn),second z _ ?_⟩
  have same : Sum.elim (values z) (Reindex.coord (Reindex.rows ℂ p (direction v i))) =
      Sum.elim x v ∘ l := by
    funext j
    cases j with
    | inl j => exact congrFun eq j
    | inr r =>
      change Reindex.coord (Reindex.rows ℂ p (direction v i)) r = v (pack α β a ⟨i,none,p r⟩)
      rw [coord_rows]
      cases p r <;> rfl
  rw [same]
  exact right_ne_zero_of_mul hn

theorem clean_open [Fintype ι] (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ x v, aeval (Sum.elim x v) R ≠ 0 → Clean i x v := by
  choose R nR good using one_chart pos cap total i
  refine ⟨∏ p, ∏ q, R p q,Finset.prod_ne_zero_iff.mpr (fun p _ =>
    Finset.prod_ne_zero_iff.mpr (fun q _ => nR p q)),?_⟩
  intro x v hn p q
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  have hp := hn p (Finset.mem_univ p)
  rw [map_prod,Finset.prod_ne_zero_iff] at hp
  exact good p q x v (hp q (Finset.mem_univ q))

variable {i : ι} {x v : TgtIdx α β a → ℂ}

private theorem Clean.tail_zero (clean : Clean i x v) (h : Adapted i x v)
    (H : Solutions (Fintype.card α) (planes ((tEquiv (a:=a)).symm x)))
    (w : Fin (Fintype.card β - a i) → ℂ)
    (hw : frame ((tEquiv (a:=a)).symm x) i (0,w) ∈ H.val) :
    frame ((tEquiv (a:=a)).symm x) i (0,w) = 0 := by
  let Y := (tEquiv (a:=a)).symm x
  let m := frame Y i (0,w)
  by_contra ne
  obtain ⟨M⟩ := marks_nonempty H
  let L : Global.Lines (H.val ⊓ planes Y i) :=
    ⟨Submodule.span ℂ {m},finrank_span_singleton ne,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hw,⟨(0,w),rfl⟩⟩⟩
  let N := Function.update M i L
  obtain ⟨p,q,z,hz⟩ := presents Y ⟨H,N⟩
  let u : Option (Fin (Fintype.card β - a i)) → ℂ :=
    fun j => ((q i).symm j).elim 1 (-z.1.2 i)
  have hn : u none ≠ 0 := by
    unfold u
    cases (q i).symm none with
    | none => exact one_ne_zero
    | some j => exact neg_ne_zero.mpr ((clean p q z hz.1).1 (.inr (.inr (.inl ⟨i,j⟩))))
  have combo := rearrange_combo Y p q i u
  have eq : (u (q i none),fun j => u (q i (some j))) = (1,-z.1.2 i) := by
    simp [u]
    rfl
  rw [eq] at combo
  have mark : (N i).val = Submodule.span ℂ {frame Y i (u none,fun j => u (some j))} := by
    apply Submodule.map_injective_of_injective (Reindex.rows ℂ p).injective
    rw [Submodule.map_span,Set.image_singleton]
    exact (hz.2.2 i).trans (by rw [combo]; rfl)
  have mem : frame Y i (u none,fun j => u (some j)) ∈ (N i).val := by
    rw [mark]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [show N i = L from Function.update_self _ _ _] at mem
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp mem
  have hi : Function.Injective (frame Y i) := by
    have h0 := (pencil_of_adapted i h).inj (some 0) i
    rwa [family_zero] at h0
  change s • frame Y i (0,w) = _ at hs
  rw [← map_smul] at hs
  exact hn ((congrArg Prod.fst (hi hs)).symm.trans (mul_zero s))

private theorem Clean.outside (clean : Clean i x v)
    (H : Solutions (Fintype.card α) (planes ((tEquiv (a:=a)).symm x))) :
    direction v i ∉ H.val ⊔ planes ((tEquiv (a:=a)).symm x) i := by
  obtain ⟨M⟩ := marks_nonempty H
  obtain ⟨p,q,z,hz⟩ := presents ((tEquiv (a:=a)).symm x) ⟨H,M⟩
  intro hm
  apply (clean p q z hz.1).2
  have he : H.val.map (Reindex.rows ℂ p).toLinearMap = graph z := hz.2.1
  rw [← he,hz.1,congrFun (rearrange_planes _ p q) i,← Submodule.map_sup]
  exact ⟨_,hm,rfl⟩

theorem Clean.separate (clean : Clean i x v) (h : Adapted i x v)
    (H : Solutions (Fintype.card α) (planes ((tEquiv (a:=a)).symm x))) :
    H.val ⊓ planes (family i x v none) i = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨hm,⟨c,w⟩,rfl⟩
  rw [family_apply] at hm ⊢
  change c • direction v i + frame ((tEquiv (a:=a)).symm x) i (0,w) ∈ H.val at hm
  by_cases hc : c = 0
  · rw [hc,zero_smul,zero_add] at hm
    rw [hc]
    change (0 : ℂ) • direction v i + frame ((tEquiv (a:=a)).symm x) i (0,w) = 0
    rw [zero_smul,zero_add]
    exact clean.tail_zero h H w hm
  exfalso
  apply clean.outside H
  have hm' : c • direction v i ∈ H.val ⊔ planes ((tEquiv (a:=a)).symm x) i :=
    Submodule.mem_sup.mpr ⟨_,hm,_,Submodule.neg_mem _ (show frame ((tEquiv (a:=a)).symm x) i
      (0,w) ∈ planes ((tEquiv (a:=a)).symm x) i from ⟨_,rfl⟩),add_neg_cancel_right _ _⟩
  simpa [hc] using Submodule.smul_mem _ c⁻¹ hm'

end Schubert.BCut
