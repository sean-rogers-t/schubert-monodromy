module

public import ThreeGlobal.ExchangePerm

/-!
# Single exchanges and the Johnson graph

The graph is described by its adjacency relation. Lifting every exchange
from one starting vertex suffices to reach every subset of the same size.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset Relation

variable {Ω Λ : Type*} {s t : Finset Λ} {u v : Λ} {r : ℕ}
  {R : Ω → Ω → Prop} {A : Ω → Finset Λ}

/-- Replace the membership of u and v. In an exchange we require u inside
the old set and v outside it. -/
def Replace (s t : Finset Λ) (u v : Λ) : Prop :=
  ∀ x, x ∈ t ↔ x = v ∨ x ≠ u ∧ x ∈ s

/-- Johnson adjacency on finite subsets. -/
def Adj (s t : Finset Λ) : Prop :=
  ∃ u ∈ s, ∃ v ∉ s, Replace s t u v

/-- Every exchange of two labels on opposite sides is realized along an edge. -/
def Lifts (R : Ω → Ω → Prop) (A : Ω → Finset Λ) : Prop :=
  ∀ P, ∀ u ∈ A P, ∀ v ∉ A P, ∃ Q, R P Q ∧ Replace (A P) (A Q) u v

theorem Replace.unique {t' : Finset Λ} (h : Replace s t u v) (h' : Replace s t' u v) :
    t = t' := Finset.ext fun x => (h x).trans (h' x).symm

theorem Replace.eq [DecidableEq Λ] (h : Replace s t u v) :
    t = insert v (s.erase u) := by
  apply Finset.ext
  intro x
  rw [h x, mem_insert, mem_erase]

theorem Replace.card (h : Replace s t u v) (hu : u ∈ s) (hv : v ∉ s) :
    t.card = s.card := by
  classical
  have pos := card_pos.mpr (show s.Nonempty from ⟨u,hu⟩)
  rw [h.eq, card_insert_of_notMem (fun he => hv (mem_of_mem_erase he)), card_erase_of_mem hu]
  omega

theorem Replace.reverse (h : Replace s t u v) (hu : u ∈ s) (hv : v ∉ s) :
    Replace t s v u := by
  intro x
  rw [h x]
  by_cases xu : x = u
  · simp [xu,hu]
  by_cases xv : x = v
  · simp [xv,hv,show v ≠ u from xv ▸ xu]
  simp [xu,xv]

theorem Replace.compl [DecidableEq Λ] [Fintype Λ] (h : Replace s t u v)
    (hu : u ∈ s) (hv : v ∉ s) : Replace sᶜ tᶜ v u := by
  intro x
  rw [mem_compl, mem_compl, h x]
  by_cases xu : x = u
  · have uv : u ≠ v := fun he => hv (he ▸ hu)
    simp [xu,uv]
  by_cases xv : x = v
  · simp [xv,show v ≠ u from xv ▸ xu]
  simp [xu,xv]

theorem Adj.symm (h : Adj s t) : Adj t s := by
  obtain ⟨a,ha,b,hb,w⟩ := h
  have ab : a ≠ b := fun he => hb (he ▸ ha)
  exact ⟨b,(w b).mpr (.inl rfl),a,by simp [w a,ab],w.reverse ha hb⟩

theorem Adj.card (h : Adj s t) : s.card = t.card := by
  obtain ⟨_,ha,_,hb,w⟩ := h
  exact (w.card ha hb).symm

/-- Each step removes one element of the source outside the target. -/
theorem johnson_connected (hc : s.card = t.card) : ReflTransGen Adj s t := by
  classical
  induction s using WellFounded.induction (measure (fun a : Finset Λ => (a \ t).card)).wf with
  | h s ih =>
    by_cases he : s = t
    · exact he ▸ ReflTransGen.refl
    obtain ⟨a,ha,at'⟩ := not_subset.mp (fun h => he (eq_of_subset_of_card_le h hc.ge))
    obtain ⟨b,hb,bs⟩ := not_subset.mp (fun h => he (eq_of_subset_of_card_le h hc.le).symm)
    have move : Replace s (insert b (s.erase a)) a b := by
      intro x
      rw [mem_insert, mem_erase]
    refine .head ⟨a,ha,b,bs,move⟩ (ih _ ?_ ((move.card ha bs).trans hc))
    change (insert b (s.erase a) \ t).card < (s \ t).card
    rw [insert_sdiff_of_mem _ hb, erase_sdiff_comm]
    exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨ha,at'⟩)

theorem Lifts.compl [DecidableEq Λ] [Fintype Λ] (h : Lifts R A) :
    Lifts R (fun P => (A P)ᶜ) := by
  intro P u hu v hv
  have uv := mem_compl.mp hu
  have vv : v ∈ A P := by simpa using hv
  obtain ⟨Q,hq,w⟩ := h P v vv u uv
  exact ⟨Q,hq,w.compl vv uv⟩

theorem Lifts.path (h : Lifts R A) {P : Ω} (walk : ReflTransGen Adj (A P) t) :
    ∃ Q, ReflTransGen R P Q ∧ A Q = t := by
  induction walk with
  | refl => exact ⟨P,.refl,rfl⟩
  | tail _ edge ih =>
    obtain ⟨Q,q,rfl⟩ := ih
    obtain ⟨a,ha,b,hb,w⟩ := edge
    obtain ⟨U,e,v⟩ := h Q a ha b hb
    exact ⟨U,q.tail e,v.unique w⟩

theorem Lifts.onto [Nonempty Ω] (h : Lifts R A) (size : ∀ P, (A P).card = r)
    (s : Finset Λ) (hs : s.card = r) : ∃ P, A P = s := by
  obtain ⟨P⟩ := (inferInstance : Nonempty Ω)
  obtain ⟨Q,_,hq⟩ := h.path (johnson_connected ((size P).trans hs.symm))
  exact ⟨Q,hq⟩

theorem Lifts.adj_iff (h : Lifts R A) (inj : Function.Injective A)
    (changes : ∀ P Q, R P Q → Adj (A P) (A Q)) (P Q : Ω) :
    R P Q ↔ Adj (A P) (A Q) := by
  refine ⟨changes P Q, ?_⟩
  rintro ⟨u,hu,v,hv,w⟩
  obtain ⟨U,e,a⟩ := h P u hu v hv
  exact inj (a.unique w) ▸ e

/-- The set acted on by the r-subset representation. -/
abbrev Subsets (Λ : Type*) (r : ℕ) := {s : Finset Λ // s.card = r}

/-- Apply a letter permutation to every element of an r-subset. -/
def subsetPerm (r : ℕ) (p : Perm Λ) : Perm (Subsets Λ r) where
  toFun s := ⟨s.val.map p.toEmbedding, (Finset.card_map _).trans s.prop⟩
  invFun s := ⟨s.val.map p.symm.toEmbedding, (Finset.card_map _).trans s.prop⟩
  left_inv s := by
    apply Subtype.ext
    exact Finset.ext fun x => by simp only [mem_map_equiv,symm_symm,Equiv.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext
    exact Finset.ext fun x => by simp only [mem_map_equiv,symm_symm,Equiv.apply_symm_apply]

theorem mem_subsetPerm (p : Perm Λ) (s : Subsets Λ r) (x : Λ) :
    x ∈ (subsetPerm r p s).val ↔ p.symm x ∈ s.val := mem_map_equiv

/-- The permutation representation on r-subsets. -/
def subsetAction (Λ : Type*) (r : ℕ) : Perm Λ →* Perm (Subsets Λ r) where
  toFun := subsetPerm r
  map_one' := by
    apply Perm.ext
    intro s
    apply Subtype.ext
    exact Finset.ext fun x => mem_subsetPerm 1 s x
  map_mul' f g := by
    apply Perm.ext
    intro s
    apply Subtype.ext
    apply Finset.ext
    intro x
    rw [Perm.mul_apply, mem_subsetPerm, mem_subsetPerm, mem_subsetPerm]
    rfl

theorem subsetAction_apply (p : Perm Λ) (s : Subsets Λ r) :
    subsetAction Λ r p s = subsetPerm r p s := rfl

end ThreePlane.Exchange.Letters
