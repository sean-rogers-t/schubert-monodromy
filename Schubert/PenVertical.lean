module

public import Schubert.PenPresent

@[expose] public section

/-! # The whole symmetric group on each good pencil

A fold is chosen after the good family has been fixed. Its image in
parameter space is an interior point, even though the fold itself
is not in the transverse covering. Arbitrarily small swaps therefore
project into one contractible puncture chart.
-/

noncomputable section
namespace Schubert.PenPresent
open Analytic FrameMap PenFamily PenNormal PenFlag PenTopo PenMotion MvPolynomial Topology
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (pos : ∀ i, 0 < a i)
    {p : MvPolynomial (TgtIdx α β a) ℚ} {R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ}

private theorem change_swap {A : Type} {d e : DecidableEq A} {π : Equiv.Perm A}
    (h : @Equiv.Perm.IsSwap A d π) : @Equiv.Perm.IsSwap A e π :=
  (show d = e from Subsingleton.elim _ _) ▸ h

include hk hm cap total in
theorem full_nearby {Y : Type} [TopologicalSpace Y] (F : C(Y,Locus α β a))
    (j : C(Base ℂ α β a,Y)) (b : Base ℂ α β a)
    (eq : F.comp j = (⟨toLocus hk hm cap total,continuous_toLocus hk hm cap total⟩ :
      C(Base ℂ α β a,Locus α β a)))
    (all : Function.Surjective ((covering hk hm cap total).monodromyPerm b))
    (γ : Path b b) (sw : ((covering hk hm cap total).monodromyPerm b (.of (.mk γ))).IsSwap) :
    Full (transverseCover hk hm cap total) F (j b) ∧
      (act (transverseCover hk hm cap total) F (γ.map j.continuous)).IsSwap := by
  let c := covering hk hm cap total
  let d := transverseCover hk hm cap total
  let g : C(Base ℂ α β a,Locus α β a) :=
    ⟨toLocus hk hm cap total,continuous_toLocus hk hm cap total⟩
  have cs := continuous_toIncidence hk hm cap total c
  have h : Full d g b := PenMotion.full_transfer c d _ g cs (fun _ => rfl) b
    (frameFiber hk hm cap total b) (frameFiber_eq hk hm cap total) all
  have s : (act d g γ).IsSwap := change_swap (swap_transfer c d _ g cs (fun _ => rfl) b
    (frameFiber hk hm cap total b) (frameFiber_eq hk hm cap total) γ (change_swap sw))
  change F.comp j = g at eq
  rw [← eq] at h s
  exact ⟨full_comp d F j _ h,s⟩

include hk hm cap total pos in
theorem on_each_line (i : ι) [DecidablePred (slots α β a i)]
    (np : p ≠ 0) (ok : Valid p) (nr : R ≠ 0) (lab : LocalLabels (G (slots α β a i) p R))
    (x : Total (G (slots α β a i) p R)) :
    Full (transverseCover hk hm cap total) (line (actual (slots α β a i) R ok) x)
      (vertical x) := by
  let e := slots α β a i
  let F := actual e R ok
  let d := transverseCover hk hm cap total
  have fin (B : Locus α β a) : Finite (project α β a ⁻¹' {B}) := by
    have := (number hk hm cap total B).1
    exact Finite.of_equiv _ (solutions B).symm
  by_cases hd : 1 < Divisorial.sheetCount ℚ α β a hk
  · obtain ⟨y₀,v,c,hv,near⟩ := swap_near hk hm cap total pos hd i nr
    let b₀ : S R := ⟨shift e v c (tEquiv (a:=a) y₀),hv⟩
    obtain ⟨U,hU,contract⟩ := local_vertical (isOpen_S R) lab b₀
    let W := (fun z : TargetSpace α β a => shift e v c (tEquiv (a:=a) z)) ⁻¹'
      (Subtype.val '' U)
    have hW : W ∈ 𝓝 y₀ := by
      have ct := (tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)).toContinuousLinearEquiv.continuous
      exact ((continuous_shift e v c).comp ct).continuousAt.preimage_mem_nhds
        ((isOpen_S R).isOpenMap_subtypeVal.image_mem_nhds hU)
    obtain ⟨b,γ,stay,sw⟩ := near W hW
    let j := place e np hv
    obtain ⟨all,s⟩ := full_nearby hk hm cap total F j b
      (compatible e hk hm cap total ok np hv) (full hk hm cap total pos b) γ sw
    have close (t) : (γ.map j.continuous t).val.1 ∈ U := by
      obtain ⟨u,hu,eq⟩ := stay t
      exact (show u = (γ.map j.continuous t).val.1 from Subtype.ext eq) ▸ hu
    obtain ⟨m,hm'⟩ := contract (j b) _ close
    rw [act_homotopic d F hm'] at s
    have move : Movable (G e p R) := fun γ ℓ => transport lab γ ℓ
    have := fin (F (j b))
    obtain ⟨δ⟩ := joined e p R (j b) x
    exact full_line_along d F move δ (full_of_vertical_swap d F move _ all m (change_swap s))
  · have hp := (Divisorial.degree_classification ℚ hk hm pos cap total).1
    let B := line F x (vertical x)
    have card : Nat.card (project α β a ⁻¹' {B}) = 1 :=
      (Nat.card_congr (solutions B)).trans ((number hk hm cap total B).2.trans
        ((same_degree hk hm cap total).symm.trans (by omega)))
    obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp card
    change Full d (line F x) (vertical x)
    intro π
    have : Subsingleton (project α β a ⁻¹' {line F x (vertical x)}) := sub
    exact ⟨Path.refl _,Subsingleton.elim _ _⟩

end Schubert.PenPresent
