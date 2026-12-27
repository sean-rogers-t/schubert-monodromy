module

public import ThreeGlobal.ExchangeRecoverPairData

/-!
# The six-point exception

A two-subset of four letters determines a partition into complementary
pairs, and a choice of one side. The pair orbitals see the partition
but do not see which side choices can be changed independently.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Six

open Equiv Finset Letters Realize

abbrev Points := Subsets (Fin 4) 2

/-- Represent each complementary pair by its side containing 0. -/
abbrev First := {s : Points // 0 ∈ s.val}

def flip (s : Points) : Points := ⟨s.valᶜ,by rw [card_compl,s.prop,Fintype.card_fin]⟩

theorem flip_flip (s : Points) : flip (flip s) = s := Subtype.ext (compl_compl _)

def choose (s : Points) : First × Bool :=
  if h : 0 ∈ s.val then (⟨s,h⟩,true) else (⟨flip s,mem_compl.mpr h⟩,false)

def read (s : First × Bool) : Points := if s.2 then s.1.val else flip s.1.val

def code : Points ≃ First × Bool where
  toFun := choose
  invFun := read
  left_inv s := by
    unfold choose
    split
    · rfl
    exact flip_flip s
  right_inv u := by
    rcases u with ⟨s,_|_⟩
    · change choose (flip s.val) = _
      have h : 0 ∉ (flip s.val).val := fun z => mem_compl.mp z s.prop
      rw [choose,dite_eq_right h]
      exact Prod.ext (Subtype.ext (flip_flip _)) rfl
    change choose s.val = _
    rw [choose,dite_eq_left s.prop]

theorem first_size : Fintype.card First = 3 := by
  have e := Nat.card_congr code
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_bool] at e
  have six : Fintype.card Points = 6 := by
    rw [← Nat.card_eq_fintype_card,subset_degree (Equiv.refl _),Fintype.card_fin]
    decide
  omega

theorem same_class (s t : Points) : (code s).1 = (code t).1 ↔ s = t ∨ flip s = t := by
  obtain ⟨⟨i,a⟩,rfl⟩ := code.symm.surjective s
  obtain ⟨⟨k,b⟩,rfl⟩ := code.symm.surjective t
  rw [code.apply_symm_apply,code.apply_symm_apply]
  have no (x y : First) : flip x.val ≠ y.val := by
    intro h
    have hy := y.prop
    rw [← h] at hy
    exact mem_compl.mp hy x.prop
  have ne (x y : First) : x.val ≠ flip y.val := (no y x).symm
  have iff (x y : First) : flip x.val = flip y.val ↔ x.val = y.val :=
    (Function.LeftInverse.injective flip_flip).eq_iff
  change i = k ↔ read (i,a) = read (k,b) ∨ flip (read (i,a)) = read (k,b)
  cases a <;> cases b <;> simp [read,no,ne,iff,flip_flip,Subtype.ext_iff]

theorem inter_zero (s t : Points) : (s.val ∩ t.val).card = 0 ↔ flip s = t := by
  constructor
  · intro h
    have d := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
    exact Subtype.ext (eq_of_subset_of_card_le
      (show t.val ⊆ s.valᶜ from fun _ a => mem_compl.mpr (fun b => disjoint_left.mp d b a))
      (by rw [card_compl,t.prop,s.prop,Fintype.card_fin])).symm
  rintro rfl
  change (s.val ∩ s.valᶜ).card = 0
  simp

theorem inter_two (s t : Points) : (s.val ∩ t.val).card = 2 ↔ s = t := by
  constructor
  · intro h
    have hs := eq_of_subset_of_card_le (inter_subset_left (s₁ := s.val) (s₂ := t.val))
      (s.prop.trans h.symm).le
    have ht := eq_of_subset_of_card_le (inter_subset_right (s₁ := s.val) (s₂ := t.val))
      (t.prop.trans h.symm).le
    exact Subtype.ext (hs.symm.trans ht)
  rintro rfl
  rw [inter_self,s.prop]

theorem block_iff (s t : Points) :
    (code s).1 = (code t).1 ↔ (s.val ∩ t.val).card ≠ 1 := by
  have small := (card_le_card (inter_subset_left (s₁ := s.val) (s₂ := t.val))).trans_eq s.prop
  rw [same_class,← inter_two,← inter_zero]
  omega

end ThreePlane.Exchange.Wreath.Six
