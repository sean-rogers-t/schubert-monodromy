module

public import ThreeGlobal.ExchangeTightProfiles

/-! A row of pairwise intersection ranks determines each nonempty meet. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Module ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Place ThreePlane.Blocks

variable {K : Type} [Field K] {u v m : ℕ} {T : Type}

local notation "Ω" => EightPoints K m u v

noncomputable def meetProfile (f : T → Ω) : ℕ × (Fin 8 → Fin 4 → ℕ) :=
  let M := ⨅ i, (f i).val
  ordinary (geometricCell K (Fin 8) (4+m)) (rows 4 (eight u v)) m M M

theorem meetProfile_pair (f : T → Ω) (x y : T)
    (e : (⨅ i, (f i).val) = (f x).val ⊓ (f y).val) :
    meetProfile f = profile (f x) (f y) := by
  unfold meetProfile profile ordinary
  dsimp only
  rw [inf_idem,e]

theorem meetProfile_zero (f : T → Ω) (x y : T) (h : (profile (f x) (f y)).1 = 0) :
    meetProfile f = eightEntry 0 := by
  have z : (f x).val ⊓ (f y).val = ⊥ := Submodule.finrank_eq_zero.mp h
  have q : (⨅ i, (f i).val) = ⊥ :=
    eq_bot_iff.mpr ((le_inf (iInf_le _ x) (iInf_le _ y)).trans_eq z)
  unfold meetProfile ordinary
  dsimp only
  rw [q,inf_idem]
  refine Prod.ext ?_ ?_
  · exact Submodule.finrank_eq_zero.mpr rfl
  funext i j
  exact Submodule.finrank_eq_zero.mpr (bot_inf_eq _)

variable [CharZero K] [IsAlgClosed K]

theorem meetProfile_least (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (f : T → Ω) (x : T) :
    ∃ y, meetProfile f = eightEntry (profile (f x) (f y)).1 ∧
      ∀ i, (profile (f x) (f y)).1 ≤ (profile (f x) (f i)).1 := by
  by_cases h : ∃ y, (profile (f x) (f y)).1 = 0
  · obtain ⟨y,h⟩ := h
    exact ⟨y,by rw [h,meetProfile_zero f x y h],fun i => by rw [h]; exact Nat.zero_le _⟩
  have star (i : T) : (profile (f x) (f i)).1 = 2 ∨ f x = f i :=
    (eight_ranks hu hv hm _ _).resolve_left (fun a => h ⟨i,a⟩)
  by_cases p : ∃ y, (profile (f x) (f y)).1 = 2
  · obtain ⟨y,p⟩ := p
    have e := eight_meet_family hu hv hm (eight_lines hu hv hm) f x y p star
    refine ⟨y,?_,?_⟩
    · rw [meetProfile_pair f x y e,p,eight_middle hu hv hm _ _ p]
    intro i
    rw [p]
    rcases star i with a|a
    · exact a.ge
    rw [← a,eight_self hu hv hm]
    exact (show 2 ≤ 4 by decide)
  have same (i : T) : f x = f i := (star i).resolve_left (fun a => p ⟨i,a⟩)
  have e : (⨅ i, (f i).val) = (f x).val ⊓ (f x).val := by
    rw [inf_idem]
    exact le_antisymm (iInf_le _ x) (le_iInf fun i => by rw [same i])
  refine ⟨x,?_,fun i => by rw [← same i]⟩
  rw [meetProfile_pair f x x e,eight_self hu hv hm]
  rfl

end ThreePlane.Exchange.Wreath.Local
