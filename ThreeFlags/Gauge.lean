module

public import ThreeCover.Front

/-!
# Adjoining independent frame coordinates

On a full flag chart, keep the essential coordinates on a divisor
and vary the triangular frame coordinates freely over their field.
The enlarged tuple still has a height-one evaluation kernel.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open MvPolynomial

variable {K L J : Type*} [Field K] [Field L] [Algebra K L] [Finite J]

/-- Independent gauge entries preserve a height-one relation among the
essential entries. The two sets of coordinates may be interleaved. -/
theorem height_adjoining_gauge (y : J → L) (S : Set J)
    (ht : (aeval (R := K) (fun j : ↥S => y j.val)).ker.height = 1)
    (hu : AlgebraicIndependent
      (IntermediateField.adjoin K (Set.range (fun j : ↥S => y j.val)))
      (fun j : ↥(Sᶜ) => y j.val)) :
    (aeval (R := K) y).ker.height = 1 := by
  classical
  let z : S → L := fun j => y j.val
  let E := IntermediateField.adjoin K (Set.range z)
  let d := (Algebra.trdeg K E).toNat
  have hc : Nat.card S = d + 1 := entryIdeal_height_eq_one_iff.mp ht
  obtain ⟨u, hi⟩ := entries_independent_selection K z
  have he : Set.range (z ∘ u) ⊆ Set.range (algebraMap E L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨fieldEntries K z (u i),rfl⟩
  -- Join a transcendence basis from S to all the gauge entries.
  let v : ↥(Sᶜ) ⊕ Fin d → J := Sum.elim Subtype.val (Subtype.val ∘ u)
  have hv : AlgebraicIndependent K (y ∘ v) := by
    have h : y ∘ v = Sum.elim (fun j : ↥(Sᶜ) => y j.val) (z ∘ u) := by
      funext i
      cases i <;> rfl
    rw [h]
    exact hi.sumElim_of_tower he hu
  have hl := entries_trdeg_lower_bound v hv
  rw [Nat.card_sum,Nat.card_fin] at hl
  have hcard := Nat.card_congr (Equiv.Set.sumCompl S)
  rw [Nat.card_sum] at hcard
  -- Full independence would already force the essential kernel to be zero.
  have hn : ¬ Nat.card J ≤ (Algebra.trdeg K
      (IntermediateField.adjoin K (Set.range y))).toNat := by
    intro hf
    have hz : AlgebraicIndependent K z :=
      (entries_independent_of_full_trdeg hf).comp Subtype.val Subtype.val_injective
    exact Ideal.ne_bot_of_height_eq_one ht (algebraicIndependent_iff_ker_eq_bot.mp hz)
  apply entryIdeal_height_eq_one_iff.mpr
  omega

end ThreePlane.Cover
