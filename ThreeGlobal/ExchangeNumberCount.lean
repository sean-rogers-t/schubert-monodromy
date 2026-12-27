module

public import ThreeGlobal.ExchangeNumberOrbit
public import ThreeGlobal.ExchangeDecode

/-!
# Counting one row of a numbered action

The count at an external label is the number of subsets in a
single fiber times the corresponding count in the quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable [Fintype Λ]

def multiplicity (z : Ω → Ω → ℕ) (x : Ω) (i : ℕ) : ℕ :=
  Nat.card {y : Ω // z x y = i}

theorem Numbering.count_first (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (x : Ω) (u : ℕ) (hu : u ≤ j) :
    multiplicity (stepNumber e w) x u =
      j.choose u * (Fintype.card Λ - j).choose u := by
  rw [multiplicity,← exchange_count e x u]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun y => ?_)
  constructor
  · intro h
    have t := (step_le_iff a e x y).mp (h.trans_le hu)
    rw [stepNumber,ite_eq_left t] at h
    exact ⟨t,h⟩
  rintro ⟨t,k⟩
  rw [stepNumber,ite_eq_left t]
  exact k

theorem Numbering.count_across (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (x : Ω) (u : ℕ) :
    multiplicity (stepNumber e w) x (j + (u+1)) =
      (Fintype.card Λ).choose j * multiplicity w (e x).1 (u+1) := by
  rw [multiplicity,multiplicity,← base_count e (fun t => w (e x).1 t = u+1)]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun y => ?_)
  rw [stepNumber]
  split_ifs with h
  · have z := (a.zero _ _).mpr h
    have := exchanges_le e x y
    omega
  exact Nat.add_left_cancel_iff

theorem Numbering.counts (a : Numbering π xs z) (x : Ω) :
    (List.range (offDiagonal xs)).map (fun i => multiplicity z x (i+1)) =
      towerCounts xs := by
  induction a with
  | point _ => rfl
  | @layer _ _ _ _ _ _ _ _ _ _ _ k e ts w prev _ _ _ ih =>
    rw [show offDiagonal ((_,k)::ts) = k + offDiagonal ts from rfl,
      List.range_add,List.map_append,towerCounts,levelCounts,← ih (e x).1,List.map_map,
      List.map_map]
    congr 1
    · refine List.map_congr_left fun i h => ?_
      exact prev.count_first e x _ (List.mem_range.mp h)
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply,Nat.add_assoc]
    exact prev.count_across e x i

end ThreePlane.Exchange.Wreath
