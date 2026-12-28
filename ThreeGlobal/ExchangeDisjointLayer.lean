module

public import ThreeGlobal.ExchangeDisjoint
public import ThreeGlobal.ExchangeLocalLayer

/-!
# A tuple with one exceptional distance

In the first layer the ordinary distances are full exchanges. In older
layers all required distances are above the current layer, so the test
projects to the quotient and every witness lifts.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

variable {V W : Type}

/-- Two distinguished points at distance r and t further points.
All other pairs of positions have distance h. -/
def Apart (d : V → V → ℕ) (h r t : ℕ) : Prop :=
  ∃ x y : V, ∃ f : Fin t → V, d x y = r ∧
    (∀ i, d x (f i) = h) ∧ (∀ i, d y (f i) = h) ∧
    ∀ i l, i ≠ l → d (f i) (f l) = h

private theorem apart_map {d : V → V → ℕ} {z : W → W → ℕ} {h r h' r' t : ℕ}
    (p : V → W) (normal : ∀ x y, d x y = h → z (p x) (p y) = h')
    (special : ∀ x y, d x y = r → z (p x) (p y) = r') :
    Apart d h r t → Apart z h' r' t := by
  rintro ⟨x,y,f,xy,hx,hy,hf⟩
  exact ⟨p x,p y,p ∘ f,special _ _ xy,fun i => normal _ _ (hx i),
    fun i => normal _ _ (hy i),fun i l ne => normal _ _ (hf i l ne)⟩

variable {Q Ω I Λ : Type} [Group Q] [Fintype Λ]
    {q : Q →* Perm I} {w : I → I → ℕ} {xs : List (ℕ × ℕ)} {j r : ℕ}

theorem apart_first (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (hi : 2*j ≤ Fintype.card Λ) (hr : 1 ≤ r) (hj : r ≤ j) (t : ℕ) :
    Apart (stepNumber e w) j r t ↔ (t+1)*j+r ≤ Fintype.card Λ := by
  let d := fun x y : Subsets Λ j => (x.val \ y.val).card
  suffices same : Apart (stepNumber e w) j r t ↔ Apart d j r t from
    same.trans (almost_disjoint hr hj)
  let p := fun x : Ω => (e x).2
  have down (k : ℕ) (le : k ≤ j) (x y : Ω) (v : stepNumber e w x y = k) :
      d (p x) (p y) = k := by
    have same := (step_le_iff a e x y).mp (v.le.trans le)
    rw [stepNumber,ite_eq_left same] at v
    exact v
  -- Lift the whole tuple into the fiber of a single vertex.
  have := a.tower.full.nonempty
  have := subset_nontrivial (hr.trans hj) hi
  obtain ⟨root⟩ := (inferInstance : Nonempty (I × Subsets Λ j)).map e.symm
  let lift := fun X : Subsets Λ j => e.symm ((e root).1,X)
  have up (k : ℕ) (X Y : Subsets Λ j) (v : d X Y = k) :
      stepNumber e w (lift X) (lift Y) = k := by
    simpa only [stepNumber,lift,apply_symm_apply,ite_true,exchanges] using v
  exact ⟨apart_map p (down j le_rfl) (down r hj),apart_map lift (up j) (up r)⟩

theorem apart_older (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (hi : 2*j ≤ Fintype.card Λ) {h r : ℕ} (hh : 0 < h) (hr : 0 < r) (t : ℕ) :
    Apart (stepNumber e w) (j+h) (j+r) t ↔ Apart w h r t := by
  let p := fun x : Ω => (e x).1
  have eq (k : ℕ) (pos : 0 < k) (x y : Ω) :
      stepNumber e w x y = j+k ↔ w (p x) (p y) = k := by
    have := exchanges_le e x y
    dsimp only [p]
    rw [stepNumber]
    split
    next same =>
      have := (a.zero _ _).mpr same
      omega
    exact Nat.add_left_cancel_iff
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (show j ≤ (univ : Finset Λ).card by
    rw [card_univ]; omega)
  let lift := fun i : I => e.symm (i,⟨S,size⟩)
  have up (k : ℕ) (pos : 0 < k) (x y : I) (v : w x y = k) :
      stepNumber e w (lift x) (lift y) = j+k := by
    apply (eq k pos _ _).mpr
    simpa only [p,lift,apply_symm_apply] using v
  exact ⟨apart_map p (fun x y => (eq h hh x y).mp) (fun x y => (eq r hr x y).mp),
    apart_map lift (up h hh) (up r hr)⟩

end ThreePlane.Exchange.Wreath.Local
