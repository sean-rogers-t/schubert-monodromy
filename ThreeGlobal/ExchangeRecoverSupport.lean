module

public import ThreeGlobal.ExchangeWreathChain

/-!
# Detecting a full wreath fiber from single-class support

A balanced subset action can have complementary pairs as blocks.
No nonidentity permutation of the letters moves only one such pair
unless that pair is the entire action. Full independence therefore
selects the correct fiber even in the middle degree.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Finset Letters

variable {G Ω Λ : Type} [Group G] {π : G →* Perm Ω} {R S : Setoid Ω}

/-- Some permutation moves a point and moves only points in its class. -/
def Supported (π : G →* Perm Ω) (R : Setoid Ω) : Prop :=
  ∃ (g : G) (x : Ω), π g x ≠ x ∧ ∀ y, π g y ≠ y → R.r x y

/-- The least invariant partition admitting a nonidentity permutation
supported in a single class. -/
structure Bottom (π : G →* Perm Ω) (R : Setoid Ω) : Prop where
  invariant : Invariant π R
  supported : Supported π R
  least : ∀ S, Invariant π S → Supported π S → R ≤ S

theorem Bottom.unique (h : Bottom π R) (k : Bottom π S) : R = S :=
  le_antisymm (h.least _ k.invariant k.supported) (k.least _ h.invariant h.supported)

theorem Bottom.supported_iff (h : Bottom π R) (s : Invariant π S) :
    Supported π S ↔ R ≤ S := by
  refine ⟨h.least _ s,fun le => ?_⟩
  obtain ⟨g,x,m,ag⟩ := h.supported
  exact ⟨g,x,m,fun y hy => le (ag y hy)⟩

variable [Fintype Λ] {j : ℕ} {T : Setoid (Subsets Λ j)}

/-- A letter permutation supported in a single block forces that block
to be the full set of subsets. -/
theorem subset_supported (hi : 2*j ≤ Fintype.card Λ)
    (inv : Invariant (subsetAction Λ j) T) (sup : Supported (subsetAction Λ j) T) :
    ∀ u v, T.r u v := by
  classical
  obtain ⟨p,s,mv,in_class⟩ := sup
  let t := subsetAction Λ j p s
  have st : T.r s t := in_class _ ((subsetAction Λ j p).injective.ne mv)
  by_contra proper
  have comp : s.valᶜ = t.val := inv.compl_of_ne hi proper st (Ne.symm mv)
  have outside (x) (hx : x ∈ s.val) : p x ∉ s.val := by
    apply mem_compl.mp
    rw [comp]
    exact ((tracks_subsetAction Λ j) p s x).mpr hx
  obtain ⟨u,nu⟩ := not_forall.mp (show ¬∀ u, T.r s u from
    fun h => proper (fun x y => T.trans (T.symm (h x)) (h y)))
  obtain ⟨a,ha,ua⟩ := not_subset.mp (show ¬s.val ⊆ u.val from fun h =>
    nu ((show s = u from Subtype.ext (eq_of_subset_of_card_le h
      (u.prop.trans s.prop.symm).le)) ▸ T.refl s))
  obtain ⟨b,hb,tb⟩ := not_subset.mp (show ¬u.val ⊆ t.val from fun h =>
    nu ((show t = u from Subtype.ext (eq_of_subset_of_card_le h
      (t.prop.trans u.prop.symm).le).symm) ▸ st))
  rw [← comp,mem_compl,not_not] at tb
  have ba : b ≠ a := fun h => ua (h ▸ hb)
  let v := subsetAction Λ j (swap a (p a)) s
  have turn := swap_move s ha (outside a ha)
  have bs : b ∈ v.val := (turn b).mpr (.inr ⟨ba,tb⟩)
  have no : p b ∉ v.val := fun h => (outside b tb)
    (((turn (p b)).mp h).resolve_left (p.injective.ne ba)).2
  have diff : v ≠ s := fun h => outside a ha (h ▸
    (show p a ∈ v.val from (turn _).mpr (.inl rfl)))
  have move : subsetAction Λ j p v ≠ v := by
    intro h
    exact no (h ▸ (((tracks_subsetAction Λ j) p v b).mpr bs :
      p b ∈ (subsetAction Λ j p v).val))
  exact proper (subsetAction_collapse (invariant_iff.mp inv)
    (in_class v move) diff.symm (outside b tb) no)

end ThreePlane.Exchange.Wreath
