module

public import ThreeGlobal.ExchangeRecover

/-!
# Class sizes for a symmetric group on equal-sized subsets

A proper invariant partition has classes of size one or two.
Complementary pairs give size two precisely at the middle layer,
where this duplicates the entire degree only on two letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {Ω Λ : Type} [Fintype Λ] {j : ℕ}

theorem classSize_one {R : Setoid Ω} (x : Ω) (h : ∀ y, R.r x y → x = y) :
    classSize R x = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨x,R.refl x⟩,fun y => Subtype.ext (h y y.prop).symm⟩

theorem classSize_bot (x : Ω) : classSize ⊥ x = 1 := classSize_one x (fun _ h => h)

theorem classSize_full {R : Setoid Ω} (x : Ω) (h : ∀ y, R.r x y) :
    classSize R x = Nat.card Ω :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

theorem classSize_two {R : Setoid Ω} {x y : Ω} (xy : R.r x y) (ne : x ≠ y)
    (other : ∀ z, R.r x z → x ≠ z → z = y) : classSize R x = 2 := by
  apply (Nat.card_eq_two_iff' (⟨x,R.refl x⟩ : {z // R.r x z})).mpr
  exact ⟨⟨y,xy⟩,fun h => ne (congrArg Subtype.val h.symm),
    fun z nz => Subtype.ext (other z z.prop (fun h => nz (Subtype.ext h.symm)))⟩

/-- Complementary pairs form an invariant partition. -/
theorem complement_pairs (lo : 1 ≤ j) (bal : Fintype.card Λ = 2*j)
    (s : Subsets Λ j) :
    ∃ R, Invariant (subsetAction Λ j) R ∧ classSize R s = 2 := by
  classical
  let R : Setoid (Subsets Λ j) := {
    r x y := x = y ∨ x.valᶜ = y.val
    iseqv := by
      constructor
      · exact fun _ => .inl rfl
      · rintro x y (rfl|e)
        · exact .inl rfl
        exact .inr (by rw [← e,compl_compl])
      rintro x y z (rfl|a) h
      · exact h
      rcases h with rfl|b
      · exact .inr a
      exact .inl (Subtype.ext (by rw [← b,← a,compl_compl])) }
  refine ⟨R,invariant_iff.mpr ?_,?_⟩
  · rintro p x y (rfl|h)
    · exact .inl rfl
    right
    ext v
    obtain ⟨u,rfl⟩ := p.surjective v
    have a : p u ∈ (subsetAction Λ j p x).val ↔ u ∈ x.val := tracks_subsetAction Λ j p x u
    have b : p u ∈ (subsetAction Λ j p y).val ↔ u ∈ y.val := tracks_subsetAction Λ j p y u
    rw [mem_compl,a,b,← h,mem_compl]
  let t : Subsets Λ j := ⟨s.valᶜ,by rw [card_compl,s.prop,bal]; omega⟩
  have ne : s ≠ t := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.val.card by rw [s.prop]; exact lo)
    exact fun e => mem_compl.mp (show u ∈ t.val from e ▸ hu) hu
  exact classSize_two (R := R) (.inr rfl) ne fun z h n => Subtype.ext (h.resolve_left n).symm

/-- The list of possible local cardinalities, with the optional middle
block displayed separately only if strictly intermediate. -/
theorem subset_sizes (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (s : Subsets Λ j) (v : ℕ) :
    (∃ R, Invariant (subsetAction Λ j) R ∧ classSize R s = v) ↔
      v = 1 ∨ (Fintype.card Λ = 2*j ∧ 2 ≤ j ∧ v = 2) ∨ v = (Fintype.card Λ).choose j := by
  classical
  constructor
  · rintro ⟨R,inv,rfl⟩
    by_cases full : ∀ x y, R.r x y
    · exact .inr (.inr ((classSize_full s (full s)).trans (subset_degree (Equiv.refl _))))
    by_cases one : ∀ y, R.r s y → s = y
    · exact .inl (classSize_one s one)
    push Not at one
    obtain ⟨t,st,ne⟩ := one
    have two := classSize_two st ne fun _ h n => inv.unique_other hi full h st n ne
    have count := congrArg Finset.card (inv.compl_of_ne hi full st ne)
    rw [card_compl,s.prop,t.prop] at count
    by_cases small : j = 1
    · exact .inr (.inr (by rw [two,small,Nat.choose_one_right]; omega))
    exact .inr (.inl ⟨by omega,by omega,two⟩)
  rintro (rfl|⟨bal,_,rfl⟩|rfl)
  · exact ⟨⊥,invariant_bot _,classSize_bot _⟩
  · exact complement_pairs lo bal s
  exact ⟨⊤,fun _ _ _ => Iff.rfl,(classSize_full s (fun _ => trivial)).trans
    (subset_degree (Equiv.refl _))⟩

end ThreePlane.Exchange.Wreath
