module

public import ThreeGlobal.ExchangeTightInputs
public import ThreeGlobal.ExchangeOppositeFlags
public import ThreeGlobal.BlockInputs
public import ThreeGlobal.RealizeSplit

/-!
# A common two-plane in the eight-flag family

For a fixed solution the first marks of the first two flags cut out two
independent lines. Every solution meeting it in dimension two contains
both lines under the indicated pair-profile hypothesis.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Module ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Place
open ThreePlane.Blocks

variable {K : Type} [Field K] [CharZero K] {u v m : ℕ}

local notation "Ω" => solutions (geometricCell K (Fin 8) (4+m)) (rows 4 (eight u v)) m

theorem eight_meet_family {T : Type} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (marks : ∀ P Q : ↥Ω, (profile P Q).1 = 2 →
      ∀ i : Fin 8, i.val < 2 → (profile P Q).2 i 0 = 1)
    (f : T → ↥Ω) (x y : T) (pair : (profile (f x) (f y)).1 = 2)
    (star : ∀ i, (profile (f x) (f i)).1 = 2 ∨ f x = f i) :
    (⨅ i, (f i).val) = (f x).val ⊓ (f y).val := by
  let a : Fin 8 → Fin 4 → ℕ := rows 4 (eight u v)
  have s : Shape a (4+m) m := by
    rw [hm]
    exact ((validInput_iff ..).mp (eight_built hu hv).valid).2
  let F (i : Fin 8) := steps (geometricCell K (Fin 8) (4+m)) a m i 0
  let L (i : Fin 8) := (f x).val ⊓ F i
  have line (i) : finrank (Generic K (Fin 8) (4+m)) ↥(L i) = 1 :=
    exact_generic s (f x) i 0
  have fixed (i : Fin 8) (hi : i.val < 2) (j : T) : L i ≤ (f j).val := by
    rcases star j with h|h
    · have eq : ((f x).val ⊓ (f j).val) ⊓ F i = L i :=
        Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ inf_le_left)
          ((marks _ _ h i hi).trans (line i).symm)
      rw [← eq]
      exact inf_le_left.trans inf_le_right
    rw [← h]
    exact inf_le_left
  have dis : Disjoint (F 0) (F 1) := by
    apply Opposite.generic_disjoint K (show (0 : Fin 8) ≠ 1 by decide)
    change m + 1 - (u+u+v) + (m + 1 - (u+u+v)) ≤ 4 + m
    omega
  have both : Disjoint (L 0) (L 1) := dis.mono inf_le_right inf_le_right
  have dim : finrank (Generic K (Fin 8) (4+m)) ↥(L 0 ⊔ L 1) = 2 := by
    rw [Realize.direct_dim both,line,line]
  have span (j : T) : L 0 ⊔ L 1 ≤ (f j).val :=
    sup_le (fixed 0 (by decide) j) (fixed 1 (by decide) j)
  have eq : L 0 ⊔ L 1 = (f x).val ⊓ (f y).val :=
    Submodule.eq_of_le_of_finrank_eq (le_inf (span x) (span y)) (dim.trans pair.symm)
  refine le_antisymm (le_inf (iInf_le _ x) (iInf_le _ y)) ?_
  rw [← eq]
  exact le_iInf span

theorem eight_meet {t : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (marks : ∀ P Q : ↥Ω, (profile P Q).1 = 2 →
      ∀ i : Fin 8, i.val < 2 → (profile P Q).2 i 0 = 1)
    (f : Fin t → ↥Ω) (x y : Fin t) (pair : (profile (f x) (f y)).1 = 2)
    (star : ∀ i, (profile (f x) (f i)).1 = 2 ∨ f x = f i) :
    (⨅ i, (f i).val) = (f x).val ⊓ (f y).val :=
  eight_meet_family hu hv hm marks f x y pair star

end ThreePlane.Exchange.Wreath.Local
