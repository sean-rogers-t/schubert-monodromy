module

public import Schubert.UnframedBranchSlots

@[expose] public section

/-!
# Counting free parameters on the normalized ramification divisor

The number of remaining slots is the sum of Grassmannian input dimensions
minus one. This count is independent of the choices of pivots and of the
transverse entry.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}


abbrev FreeSlots (p : ι → α) (q : Pivots β a) :=
  (β × α) ⊕ Σ i : ι,
    ({r : α // r ≠ p i} × Option (Tails β a i)) ⊕
      ({r : β // r ∉ Set.range (q i)} × Tails β a i)

def slotsEquiv (p : ι → α) (q : Pivots β a) :
    FreeSlots p q ≃ {l // Free p q l} where
  toFun
    | .inl x => ⟨.inr (.inl x),trivial⟩
    | .inr ⟨i,.inl (⟨r,h⟩,none)⟩ => ⟨.inl (.inl (r,i)),h⟩
    | .inr ⟨i,.inl (⟨r,h⟩,some j)⟩ => ⟨.inr (.inr (.inr ⟨i,r,j⟩)),h⟩
    | .inr ⟨i,.inr (⟨r,h⟩,j)⟩ => ⟨.inl (.inr (⟨i,j⟩,r)),fun t eq => h ⟨t,eq.symm⟩⟩
  invFun
    | ⟨.inr (.inl x),_⟩ => .inl x
    | ⟨.inl (.inl (r,i)),h⟩ => .inr ⟨i,.inl (⟨r,h⟩,none)⟩
    | ⟨.inr (.inr (.inr ⟨i,r,j⟩)),h⟩ => .inr ⟨i,.inl (⟨r,h⟩,some j)⟩
    | ⟨.inl (.inr (⟨i,j⟩,r)),h⟩ =>
      .inr ⟨i,.inr (⟨r,fun ⟨t,eq⟩ => h t eq.symm⟩,j)⟩
    | ⟨.inr (.inr (.inl _)),h⟩ => False.elim h
  left_inv := by
    rintro (_|⟨i,⟨r,_|j⟩|⟨r,j⟩⟩) <;> rfl
  right_inv := by
    rintro ⟨((⟨_,_⟩|⟨⟨_,_⟩,_⟩)|(_|_|⟨_,_,_⟩)),h⟩ <;> first | rfl | exact False.elim h

variable [Fintype α] [Fintype ι]

theorem count_free (p : ι → α) (q : Pivots β a) :
    Nat.card {l // Free p q l} = Fintype.card β * Fintype.card α +
      ∑ i, ((Fintype.card α - 1) * ((Fintype.card β - a i) + 1) +
        (Fintype.card β - (Fintype.card β - a i)) * (Fintype.card β - a i)) := by
  classical
  rw [← Nat.card_congr (slotsEquiv p q),Nat.card_eq_fintype_card]
  unfold FreeSlots
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : Fintype.card (Set.range (q i)) = Fintype.card β - a i :=
    (Fintype.card_congr (Equiv.ofInjective _ (q i).injective)).symm.trans (Fintype.card_fin _)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_option,
    Fintype.card_subtype_compl (fun r => r = p i), Fintype.card_subtype_eq,
    Fintype.card_subtype_compl (fun r => r ∈ Set.range (q i)),h]
  simp [Tails]

theorem count_delete {σ : Type*} [Finite σ] {P : σ → Prop} {b : σ} (h : P b) :
    Nat.card {l // P l ∧ l ≠ b} + 1 = Nat.card {l // P l} := by
  classical
  let _ := Fintype.ofFinite σ
  let t := (⟨b,h⟩ : {l // P l})
  let e : {l : {l // P l} // l ≠ t} ≃ {l // P l ∧ l ≠ b} :=
    { toFun := fun x => ⟨x.val.val,x.val.property,fun eq => x.property (Subtype.ext eq)⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,fun eq => x.property.2 (congrArg Subtype.val eq)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun l => l = t),Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨t⟩)

/-- Dimension of the ordered product of the input Grassmannians. -/
def inputDimension (α β : Type*) [Fintype α] [Fintype β] (a : ι → ℕ) : ℕ :=
  ∑ i, (1 + (Fintype.card β - a i)) *
    (Fintype.card α + Fintype.card β - (1 + (Fintype.card β - a i)))

theorem parameter_count (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    {p : ι → α} {q : Pivots β a} {b : SrcIdx α β a} (free : Free p q b) :
    Nat.card (Remaining p q b) + 1 = inputDimension α β a := by
  rw [Remaining,count_delete free,count_free,Nat.mul_comm,← total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := cap i
  have m : Fintype.card β - (Fintype.card β - a i) = a i := by omega
  have d : Fintype.card α + Fintype.card β - (1 + (Fintype.card β - a i)) =
      Fintype.card α - 1 + a i := by omega
  rw [m,d]
  ring

end Schubert.BranchChart
