module

public import ThreeGlobal.ExchangeRecoverPairs
import Mathlib.Data.Finset.Powerset

/-!
# Choosing the removed and added letters independently

The bijection handles every natural exchange size, including the
diagonal and sizes for which the sphere is empty.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Valency

open Equiv Letters Finset

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j u : ℕ}

abbrev Sphere (s : Subsets Λ j) (u : ℕ) :=
  {t : Subsets Λ j // (s.val \ t.val).card = u}

abbrev Choices (s : Subsets Λ j) (u : ℕ) :=
  ↥(s.val.powersetCard u) × ↥(s.valᶜ.powersetCard u)

variable {s : Subsets Λ j}

def separate (t : Sphere s u) : Choices s u :=
  (⟨s.val \ t.val.val,mem_powersetCard.mpr ⟨sdiff_subset,t.prop⟩⟩,
    ⟨t.val.val \ s.val,mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,by
      apply Eq.trans _ t.prop
      rw [card_sdiff,card_sdiff,t.val.prop,s.prop,inter_comm]⟩⟩)

theorem replace_card (p : Choices s u) : ((s.val \ p.1.val) ∪ p.2.val).card = j := by
  obtain ⟨ha,ca⟩ := mem_powersetCard.mp p.1.prop
  obtain ⟨hb,cb⟩ := mem_powersetCard.mp p.2.prop
  have dis : Disjoint (s.val \ p.1.val) p.2.val :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp (hb hy) (mem_sdiff.mp hx).1
  rw [card_union_of_disjoint dis,cb.trans ca.symm,card_sdiff_add_card_eq_card ha,s.prop]

theorem removed (p : Choices s u) : s.val \ (s.val \ p.1.val ∪ p.2.val) = p.1.val := by
  have ha := (mem_powersetCard.mp p.1.prop).1
  have hb := (mem_powersetCard.mp p.2.prop).1
  ext i
  simp only [mem_sdiff,mem_union]
  have a := @ha i
  have b : i ∈ p.2.val → i ∉ s.val := fun h => mem_compl.mp (hb h)
  tauto

theorem added (p : Choices s u) : (s.val \ p.1.val ∪ p.2.val) \ s.val = p.2.val := by
  have hb := (mem_powersetCard.mp p.2.prop).1
  ext i
  simp only [mem_sdiff,mem_union]
  have b : i ∈ p.2.val → i ∉ s.val := fun h => mem_compl.mp (hb h)
  tauto

def combine (p : Choices s u) : Sphere s u :=
  ⟨⟨(s.val \ p.1.val) ∪ p.2.val,replace_card p⟩,
    (congrArg Finset.card (removed p)).trans (mem_powersetCard.mp p.1.prop).2⟩

def sphereEquiv (s : Subsets Λ j) (u : ℕ) : Sphere s u ≃ Choices s u where
  toFun := separate
  invFun := combine
  left_inv t := by
    refine Subtype.ext (Subtype.ext (Finset.ext fun i => ?_))
    change i ∈ (s.val \ (s.val \ t.val.val) ∪ t.val.val \ s.val) ↔ i ∈ t.val.val
    simp only [mem_sdiff,mem_union]
    tauto
  right_inv p := Prod.ext (Subtype.ext (removed p)) (Subtype.ext (added p))

theorem sphere_card (s : Subsets Λ j) (u : ℕ) :
    Nat.card (Sphere s u) = j.choose u * (Fintype.card Λ - j).choose u := by
  rw [Nat.card_congr (sphereEquiv s u),Choices,Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe,card_powersetCard,card_powersetCard,
    card_compl,s.prop]

end ThreePlane.Exchange.Wreath.Valency
