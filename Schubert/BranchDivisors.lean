module

public import Schubert.BranchCompare
public import Schubert.HeightOneSource
public import Schubert.HeightOneFrames

@[expose] public section

/-!
# Irreducibility and codimension of the branch and ramification closures

There is no assumption about the existence of a generic framed divisor.
Either the entire finite part is étale or a single generic point covers
the ramification set. All statements use the actual projection over k.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

theorem coheight_one_le {X : Scheme.{u}} [IrreducibleSpace X] {x : X} {U : X.Opens}
    (ne : (U : Set X).Nonempty) (out : x ∉ U) : 1 ≤ Order.coheight x := by
  obtain ⟨y,hy⟩ := ne
  have lt : x < genericPoint X := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)) (fun h => out
      (((Scheme.le_iff_specializes.mp h).trans (genericPoint_specializes y)).mem_open U.isOpen hy))
  exact (show 1 ≤ Order.coheight (genericPoint X) + 1 by simp).trans (Order.coheight_add_one_le lt)

variable [CharZero k] {x : Relative.Marked k α β a}

theorem height_bounds [DecidableEq β] [DecidableEq ι]
    {e : (ι × β) ≃ Out α β ι a} (h : TopFrame k e x)
    (dim : 0 < Fintype.card α + Fintype.card β) :
    Order.coheight x ≤ 1 ∧ Order.coheight (projection k α β a x) ≤ 1 := by
  classical
  obtain ⟨q,hq,T,hz,hg,hs,rfl⟩ := h
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine ⟨hz.coheight_le_one k dim (hg.lines dim hz) hs.prime,?_⟩
  rw [project_point,← hz.inputs]
  exact principal_coheight k _ hz.full (Elimination.principal_divisor hs.branch)

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem positive_heights (hx : x ∈ ramificationSet k α β a) :
    1 ≤ Order.coheight x ∧ 1 ≤ Order.coheight (projection k α β a x) := by
  let := irreducible_source k hk hm cap total
  let := irreducible_base (β := β) (a := a) k hk
  obtain ⟨V,hV,-,-,-,-,et⟩ := finite_etale_open k hk hm cap total
  have out := ((ramification_iff k x).mp hx).2
  have hnot : projection k α β a x ∉ V := fun v =>
    out (ProperOpen.preimage_etale _ V et v)
  refine ⟨coheight_one_le (U := projection k α β a ⁻¹ᵁ V) ?_ hnot,coheight_one_le hV hnot⟩
  obtain ⟨y,hy⟩ := hV
  let := onto k hk hm cap total
  obtain ⟨z,rfl⟩ := (projection k α β a).surjective y
  exact ⟨z,hy⟩

omit [CharZero k] in
theorem etale_of_empty (he : ¬ (branchSet k α β a).Nonempty) :
    Etale (projection k α β a ∣_ finiteOpen k α β a) := by
  apply ProperOpen.etale_over _ _ _ (ProperOpen.etale_part _)
  intro z hz
  by_contra hn
  apply he
  rw [← image_eq_branch]
  exact ⟨_,z,(ramification_iff k _).mpr ⟨hz,hn⟩,rfl⟩

include hk hm pos cap total in
theorem branch_generic [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a) (h : (branchSet k α β a).Nonempty) :
    ∃ x, TopFrame k e x ∧ x ∈ ramificationSet k α β a ∧
      IsGenericPoint x (closure (ramificationSet k α β a)) ∧
      IsGenericPoint (projection k α β a x) (closure (branchSet k α β a)) ∧
      Order.coheight x = 1 ∧ Order.coheight (projection k α β a x) = 1 := by
  have e₁ := locus_eq k hk cap total
  rw [← image_eq_branch] at h
  obtain ⟨z,hz⟩ := Set.image_nonempty.mp h
  obtain ⟨x,hx,mem,g,r⟩ := critical_generic hk hm pos cap total e ⟨z,e₁.symm ▸ hz⟩
  rw [e₁] at mem g r
  rw [image_eq_branch] at r
  have lo := positive_heights k hk hm cap total mem
  have hi := height_bounds k hx (Nat.add_pos_left hk _)
  exact ⟨x,hx,mem,g,r,le_antisymm hi.1 lo.1,le_antisymm hi.2 lo.2⟩

include hk hm pos cap total in
theorem branch_dichotomy :
    (branchSet k α β a = ∅ ∧ Etale (projection k α β a ∣_ finiteOpen k α β a)) ∨
    (IsIrreducible (closure (ramificationSet k α β a)) ∧
      IsIrreducible (closure (branchSet k α β a)) ∧
      ∃ x ∈ ramificationSet k α β a,
        IsGenericPoint x (closure (ramificationSet k α β a)) ∧
        IsGenericPoint (projection k α β a x) (closure (branchSet k α β a)) ∧
        Order.coheight x = 1 ∧ Order.coheight (projection k α β a x) = 1) := by
  classical
  by_cases h : (branchSet k α β a).Nonempty
  · obtain ⟨e⟩ := exists_equiv a cap total
    obtain ⟨x,-,mem,g,r,u,v⟩ := branch_generic k hk hm pos cap total e h
    exact Or.inr ⟨g.isIrreducible,r.isIrreducible,x,mem,g,r,u,v⟩
  exact Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp h,etale_of_empty k h⟩

end Schubert.Divisorial
