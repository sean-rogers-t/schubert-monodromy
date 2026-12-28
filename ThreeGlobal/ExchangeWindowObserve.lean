module

public import ThreeGlobal.ExchangeWindowParse
public import ThreeGlobal.ExchangeDisjointLayer

/-! Tests restricted to the visible distances of a layer. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] [Fintype Λ]
    {π : G →* Perm Ω} {q : Q →* Perm I} {z : Ω → Ω → ℕ} {w : I → I → ℕ}
    {xs : List (ℕ × ℕ)} {j L : ℕ} {e : Ω ≃ I × Subsets Λ j}
    {bs : List ℕ} {cut : ℕ → Bool} {test : Probe}

/-- bs is an ordered list of symbols for the successive positive
distance ranks, one per attained value. The symbols may have gaps. -/
structure Observes (z : Ω → Ω → ℕ) (L : ℕ) (bs : List ℕ)
    (cut : ℕ → Bool) (test : Probe) : Prop where
  boundary : ∀ i < bs.length, cut (atIndex bs i) = true ↔ Closed z (i+1)
  apart : ∀ i < bs.length, ∀ r < bs.length, ∀ t, t+2 ≤ L →
    (test (atIndex bs i) (atIndex bs r) t = true ↔ Apart z (i+1) (r+1) t)

theorem closed_older (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (hi : 2*j ≤ Fintype.card Λ) {r : ℕ} (hr : 0 < r) :
    Closed (stepNumber e w) (j+r) ↔ Closed w r := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (show j ≤ (univ : Finset Λ).card by
    rw [card_univ]; omega)
  let p := fun x => (e x).1
  let f := fun i => e.symm (i,⟨t,ht⟩)
  have eq (x y : Ω) : stepNumber e w x y < j+r ↔ w (p x) (p y) < r := by
    have := exchanges_le e x y
    rw [stepNumber]
    unfold p
    split
    next same => rw [(a.zero _ _).mpr same]; omega
    omega
  have lift (x y : I) : stepNumber e w (f x) (f y) < j+r ↔ w x y < r := by
    rw [eq]
    simp only [p,f,apply_symm_apply]
  constructor
  · intro h x y u xy yu
    exact (lift x u).mp (h _ _ _ ((lift x y).mpr xy) ((lift y u).mpr yu))
  intro h x y u xy yu
  exact (eq x u).mpr (h _ _ _ ((eq x y).mp xy) ((eq y u).mp yu))

theorem Observes.tail (a : Numbering q xs w) (hi : 2*j ≤ Fintype.card Λ)
    (o : Observes (stepNumber e w) L bs cut test) :
    Observes w L (bs.drop j) cut test := by
  constructor
  · intro i h
    rw [List.length_drop] at h
    have ok := o.boundary (j+i) (by omega)
    rw [Nat.add_assoc,closed_older a e hi (Nat.succ_pos i)] at ok
    simpa only [atIndex,List.getElem?_drop] using ok
  intro i h r hr t ht
  rw [List.length_drop] at h hr
  have ok := o.apart (j+i) (by omega) (j+r) (by omega) t ht
  rw [Nat.add_assoc j i,Nat.add_assoc j r,apart_older a e hi (Nat.succ_pos i)
    (Nat.succ_pos r)] at ok
  simpa only [atIndex,List.getElem?_drop] using ok

end ThreePlane.Exchange.Wreath.Local
