module

public import ThreeGlobal.ExchangeClosureLayer

/-!
# Counting the exchange isometries at one parent

When both halves have the same size and that size is at least two,
a second copy of the letter group acts by complemented subsets.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j : ℕ}

/-- Balanced nonsingleton subset actions admit a mirror. -/
def mirrorLevel (N j : ℕ) := 2 ≤ j ∧ 2*j = N

instance (N j : ℕ) : Decidable (mirrorLevel N j) := by
  unfold mirrorLevel
  infer_instance

namespace Isometries

def normal (j : ℕ) (p : Perm Λ) : Isometries (@Johnson.dist Λ _ j) :=
  ⟨subsetAction Λ j p,Johnson.action_dist p⟩

theorem normal_injective (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Function.Injective (normal (Λ := Λ) j) :=
  fun _ _ h => subsetAction_injective lo (by omega) (congrArg Subtype.val h)

def reversed (bal : 2*j = Fintype.card Λ) (p : Perm Λ) :
    Isometries (@Johnson.dist Λ _ j) :=
  ⟨Johnson.mirror bal * subsetAction Λ j p,
    fun x y => (Johnson.mirror_dist bal _ _).trans (Johnson.action_dist p x y)⟩

theorem normal_ne_reversed (lo : 2 ≤ j) (bal : 2*j = Fintype.card Λ)
    (p q : Perm Λ) : normal j p ≠ reversed bal q := by
  intro e
  have h : subsetAction Λ j p = Johnson.mirror bal * subsetAction Λ j q :=
    congrArg Subtype.val e
  apply Johnson.mirror_outside lo bal
  refine ⟨p*q⁻¹,?_⟩
  rw [map_mul,map_inv,h,mul_inv_cancel_right]

/-- A copy of the letter group for each of the two orientations. -/
theorem both (lo : 2 ≤ j) (bal : 2*j = Fintype.card Λ) :
    Function.Bijective (Sum.elim (normal j) (reversed bal)) := by
  have inj := normal_injective (show 1 ≤ j by omega) bal.le
  constructor
  · rintro (p|p) (q|q) e
    · exact congrArg Sum.inl (inj e)
    · exact (normal_ne_reversed lo bal _ _ e).elim
    · exact (normal_ne_reversed lo bal _ _ e.symm).elim
    have eq : Johnson.mirror bal * subsetAction Λ j p =
        Johnson.mirror bal * subsetAction Λ j q := congrArg Subtype.val e
    exact congrArg Sum.inr (inj (Subtype.ext (mul_left_cancel eq)))
  rintro ⟨F,pres⟩
  by_cases aligned : Johnson.Oriented F
  · obtain ⟨p,h⟩ := Johnson.lift F (by omega) bal.le pres (fun _ _ => aligned)
    exact ⟨.inl p,Subtype.ext h.symm⟩
  obtain ⟨p,h⟩ := Johnson.Preserves.alternative pres lo bal aligned
  exact ⟨.inr p,Subtype.ext h.symm⟩

theorem only (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (no : ¬ mirrorLevel (Fintype.card Λ) j) : Function.Bijective (normal (Λ := Λ) j) := by
  refine ⟨normal_injective lo hi,?_⟩
  rintro ⟨F,pres⟩
  obtain ⟨p,h⟩ := Johnson.lift F lo hi pres (fun m e => (no ⟨m,e⟩).elim)
  exact ⟨p,Subtype.ext h.symm⟩

theorem local_count (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Nat.card (Isometries (@Johnson.dist Λ _ j)) =
      (if mirrorLevel (Fintype.card Λ) j then 2 else 1) * (Fintype.card Λ).factorial := by
  split_ifs with h
  · let e := Equiv.ofBijective _ (both h.1 h.2)
    rw [← Nat.card_congr e,Nat.card_sum,Nat.card_perm,Nat.card_eq_fintype_card,two_mul]
  let e := Equiv.ofBijective _ (only lo hi h)
  rw [← Nat.card_congr e,Nat.card_perm,Nat.card_eq_fintype_card,one_mul]

end Isometries

end ThreePlane.Exchange.Wreath
