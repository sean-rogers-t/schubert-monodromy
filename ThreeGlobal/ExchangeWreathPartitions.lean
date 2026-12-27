module

public import ThreeGlobal.ExchangeWreath

/-!
# Invariant partitions of a subset action

Every proper invariant relation relates each subset at most to itself
and its complement. In particular all invariant equivalences are comparable.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Ω Λ : Type} [Group G] {π : G →* Perm Ω} {B C : Setoid Ω}

/-- Comparability of all invariant partitions under refinement. -/
def Chain (π : G →* Perm Ω) : Prop :=
  ∀ B C, Invariant π B → Invariant π C → B ≤ C ∨ C ≤ B

theorem invariant_iff : Invariant π B ↔ ∀ g x y, B.r x y → B.r (π g x) (π g y) := by
  constructor
  · exact fun h g x y => (h g x y).mpr
  intro h g x y
  refine ⟨fun s => ?_,h g x y⟩
  simpa using h g⁻¹ _ _ s

theorem chain_of_primitive (h : Primitive π) : Chain π := by
  intro B C hb _
  rcases h B (invariant_iff.mp hb) with t|t
  · exact .inl (fun x y h => (t x y h) ▸ C.refl x)
  exact .inr (fun x y _ => t x y)

variable [Fintype Λ] {r : ℕ} {R T : Setoid (Subsets Λ r)} {s t : Subsets Λ r}

theorem Invariant.compl_of_ne [DecidableEq Λ] (h : Invariant (subsetAction Λ r) R)
    (size : 2*r ≤ Fintype.card Λ) (proper : ¬∀ u v, R.r u v)
    (st : R.r s t) (ne : s ≠ t) : s.valᶜ = t.val := by
  apply eq_of_subset_of_card_le
  · intro v hv
    by_contra vt
    exact proper (subsetAction_collapse (invariant_iff.mp h) st ne (mem_compl.mp hv) vt)
  rw [card_compl,s.prop,t.prop]
  omega

theorem Invariant.unique_other (h : Invariant (subsetAction Λ r) R)
    (size : 2*r ≤ Fintype.card Λ) (proper : ¬∀ u v, R.r u v)
    {u : Subsets Λ r} (st : R.r s t) (su : R.r s u) (nt : s ≠ t) (nu : s ≠ u) :
    t = u := by
  classical
  exact Subtype.ext ((h.compl_of_ne size proper st nt).symm.trans
    (h.compl_of_ne size proper su nu))

theorem subset_chain (size : 2*r ≤ Fintype.card Λ) : Chain (subsetAction Λ r) := by
  classical
  intro R T h k
  by_cases hr : ∀ u v, R.r u v
  · exact .inr (fun u v _ => hr u v)
  by_cases ht : ∀ u v, T.r u v
  · exact .inl (fun u v _ => ht u v)
  by_cases trivial : ∀ u v, R.r u v → u = v
  · exact .inl (fun u v uv => (trivial u v uv) ▸ T.refl u)
  push Not at trivial
  obtain ⟨u,v,uv,ne⟩ := trivial
  right
  intro s t st
  by_cases eq : s = t
  · exact eq ▸ R.refl s
  obtain ⟨p,rfl⟩ := subset_transitive u s
  have rel := (h p _ _).mpr uv
  have eqv : subsetAction Λ r p v = t := Subtype.ext
    ((h.compl_of_ne size hr rel ((subsetAction Λ r p).injective.ne ne)).symm.trans
      (k.compl_of_ne size ht st eq))
  exact eqv ▸ rel

/-- Every permitted label action has two distinct points. -/
theorem subset_nontrivial (lo : 1 ≤ r) (hi : 2*r ≤ Fintype.card Λ) :
    Nontrivial (Subsets Λ r) := by
  classical
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset Λ))
    (show r ≤ univ.card by rw [card_univ]; omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < sᶜ.card by rw [card_compl]; omega)
  let t : Subsets Λ r := ⟨s,hs⟩
  refine ⟨⟨t,subsetAction Λ r (swap a b) t,fun eq => ?_⟩⟩
  have h := ((swap_move t ha (mem_compl.mp hb)) b).mpr (.inl rfl)
  rw [← eq] at h
  exact mem_compl.mp hb h

end ThreePlane.Exchange.Wreath

