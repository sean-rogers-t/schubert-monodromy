module

public import ThreeGlobal.ExchangeTightContrast
public import ThreeGlobal.ExchangeTightEuler
public import ThreeGlobal.ExchangeTightEight
public import ThreeGlobal.ExchangeTightMeet

/-!
# Prescribed-row ranks at all meets in the two-layer family

Each nonempty collection has intersection zero, a solution, or the common
two-plane of a pair. The flag steps are indexed by rows of the input and
need not be the same absolute steps for different inputs.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Module ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Place ThreePlane.Blocks

variable {K : Type} [Field K] [CharZero K] {u v m : ℕ}

abbrev EightPoints (K : Type) [Field K] (m u v : ℕ) :=
  ↥(solutions (geometricCell K (Fin 8) (4+m)) (rows 4 (eight u v)) m)

local notation "Ω" => EightPoints K m u v

def eightEntry (r : ℕ) : ℕ × (Fin 8 → Fin 4 → ℕ) :=
  (r,fun i j => if r = 4 then j.val+1 else if r = 2 then
    (if (if i.val < 2 then 0 else 2 : Fin 4) ≤ j then 1 else 0) +
    (if (3 : Fin 4) ≤ j then 1 else 0) else 0)

theorem eight_middle (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (P Q : Ω) (h : (profile P Q).1 = 2) :
    profile P Q = eightEntry 2 := by
  let a : Fin 8 → Fin 4 → ℕ := rows 4 (eight u v)
  have s : Shape a (4+m) m := by
    rw [hm]
    exact ((validInput_iff ..).mp (eight_built hu hv).valid).2
  obtain ⟨p,q,lt,w,l,r⟩ := two_jumps s P Q h
  obtain ⟨hp,hq⟩ := eight_jumps hu hv hm p q lt l r
  refine Prod.ext h ?_
  funext i j
  refine (w i j).trans ?_
  rw [hp,hq]
  rfl

theorem eight_lines (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (P Q : Ω) (h : (profile P Q).1 = 2) (i : Fin 8) (hi : i.val < 2) :
    (profile P Q).2 i 0 = 1 := by
  rw [eight_middle hu hv hm _ _ h]
  simp [eightEntry]
  omega

theorem eight_self (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v)) (P : Ω) :
    profile P P = eightEntry 4 := by
  let a : Fin 8 → Fin 4 → ℕ := rows 4 (eight u v)
  have s : Shape a (4+m) m := by
    rw [hm]
    exact ((validInput_iff ..).mp (eight_built hu hv).valid).2
  unfold profile ordinary
  rw [inf_idem]
  exact Prod.ext P.property.1 (funext fun i => funext (exact_generic s P i))

variable [IsAlgClosed K]

theorem eight_ranks (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v)) (P Q : Ω) :
    (profile P Q).1 = 0 ∨ (profile P Q).1 = 2 ∨ P = Q := by
  have h := eight_answer hu hv
  rw [← hm] at h
  obtain ⟨va,_,_,ga,_⟩ := (classify_positive K ..).mp h
  have s := ((validInput_iff ..).mp va).2
  obtain ⟨⟨z,g⟩,_⟩ := ordered_flag_numbers s P ((decode_flags s P _).mpr ga)
  have e := tight_flags s g rfl P Q
  change (4 : ℤ) - ((profile P Q).1 : ℤ) = 2 * (z P Q : ℤ) at e
  by_cases t : (profile P Q).1 = 0 ∨ (profile P Q).1 = 2
  · exact t.imp_right Or.inl
  right
  right
  apply Subtype.ext
  have w : finrank (Generic K (Fin 8) (4+m)) ↥(P.val ⊓ Q.val) = 4 :=
    show (profile P Q).1 = 4 by omega
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (w.trans P.property.1.symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (w.trans Q.property.1.symm))

end ThreePlane.Exchange.Wreath.Local
