module

public import ThreePlane.Critical

/-!
Cut each flag at the last kernel subspace killed by a rank-one
Grassmannian tangent. Empty sides are represented by zero and the
full ambient space respectively.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

def selectStep (U : ι → J → Submodule F V) (r : ι → Option J)
    (defaultStep : Submodule F V) (i : ι) :=
  (r i).elim defaultStep (U i)

lemma selected_step (U : ι → J → Submodule F V) (r : ι → Option J)
    (P : Submodule F V) (i : ι) :
    selectStep U r P i = P ∨ ∃ j, selectStep U r P i = U i j := by
  unfold selectStep
  cases r i with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j,rfl⟩

section Cut
variable [LinearOrder J] [Finite J]

private lemma last_index (C : J → Prop) :
    ∃ r : Option J, (∀ j, r = some j → C j) ∧
      ∀ j, C j → ∃ l, r = some l ∧ j ≤ l := by
  classical
  by_cases h : {j | C j}.Nonempty
  · obtain ⟨l, hl, hmax⟩ := (Set.toFinite _).exists_maximal h
    refine ⟨some l, ?_, fun j hj => ⟨l,rfl,?_⟩⟩
    · intro j he
      cases he
      exact hl
    rcases le_total j l with h | h
    · exact h
    exact hmax hj h
  exact ⟨none, by simp, fun j hj => (h ⟨j,hj⟩).elim⟩

/-- The covering alternative remains valid on any other flags with
the same indexing. -/
theorem flag_cut (C : ι → J → Prop) :
    ∃ r s : ι → Option J, (∀ i j, r i = some j → C i j) ∧
      (∀ i j, s i = some j → ¬ C i j) ∧
      ∀ i j, (∃ l, r i = some l ∧ j ≤ l) ∨ (∃ l, s i = some l ∧ l ≤ j) := by
  classical
  choose r hr hrl using fun i => last_index (C i)
  choose s hs hsl using fun i => last_index (J := OrderDual J) (fun j => ¬ C i j)
  exact ⟨r, s, hr, hs, fun i j => (Classical.em (C i j)).imp (hrl i j) (hsl i j)⟩

end Cut

variable {H E P : Submodule F V} [FiniteDimensional F V]

theorem hyperplane_sum (he : E ≤ H) (hh : finrank F H ≤ finrank F E + 1)
    (hn : ¬ H ⊓ P ≤ E) : H ≤ E ⊔ (H ⊓ P) := by
  have hlt : E < E ⊔ (H ⊓ P) :=
    lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_le (sup_le he inf_le_left) (by omega)).ge

theorem hyperplane_image {X : End F V}
    (he : E ≤ H) (hh : finrank F H ≤ finrank F E + 1)
    (hn : ¬ H ⊓ P ≤ E) (hk : E.map X ≤ H)
    (ht : ∀ v ∈ H ⊓ P, X v ∈ H ⊔ P) : ∀ v ∈ H, X v ∈ H ⊔ P := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hyperplane_sum he hh hn hv)
  rw [map_add]
  exact (H ⊔ P).add_mem
    ((le_sup_left : H ≤ H ⊔ P) (hk (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))) (ht _ hy)

end ThreePlane
