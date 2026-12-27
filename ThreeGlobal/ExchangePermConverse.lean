module

public import ThreeGlobal.ExchangePermAction

/-!
# Primitivity of the symmetric action on subsets

When two distinct r-subsets are equivalent, a spare letter gives an
equivalent adjacent pair. Swaps inside the two sides of the first
subset move this equivalence to all its neighbors.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset Relation

variable {Λ : Type*} {r : ℕ} {u v : Λ}

theorem tracks_subsetAction (Λ : Type*) (r : ℕ) :
    Tracks (subsetAction Λ r) (MonoidHom.id (Perm Λ)) Subtype.val := by
  intro g s x
  change g x ∈ (subsetPerm r g s).val ↔ _
  rw [mem_subsetPerm,g.symm_apply_apply]

section Swaps

variable [DecidableEq Λ]

theorem swap_move (s : Subsets Λ r) (hu : u ∈ s.val) (hv : v ∉ s.val) :
    Replace s.val (subsetAction Λ r (swap u v) s).val u v := by
  intro x
  rw [subsetAction_apply,mem_subsetPerm,← Perm.inv_def,swap_inv]
  have uv : u ≠ v := fun e => hv (e ▸ hu)
  by_cases xu : x = u
  · simp [xu,uv,hv]
  by_cases xv : x = v
  · simp [xv,hu]
  rw [swap_apply_of_ne_of_ne xu xv]
  simp [xu,xv]

theorem swap_fixed (s : Subsets Λ r) (h : u ∈ s.val ↔ v ∈ s.val) :
    subsetAction Λ r (swap u v) s = s := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  rw [subsetAction_apply,mem_subsetPerm,← Perm.inv_def,swap_inv]
  by_cases xu : x = u
  · rw [xu,swap_apply_left]
    exact h.symm
  by_cases xv : x = v
  · rw [xv,swap_apply_right]
    exact h
  rw [swap_apply_of_ne_of_ne xu xv]

end Swaps

/-- Transitivity follows by realizing each single exchange by a swap. -/
theorem subset_transitive (s t : Subsets Λ r) : ∃ p, subsetAction Λ r p s = t := by
  classical
  suffices ∀ u, ReflTransGen Adj s.val u → ∃ p, (subsetAction Λ r p s).val = u by
    obtain ⟨p,hp⟩ := this t.val (johnson_connected (s.prop.trans t.prop.symm))
    exact ⟨p,Subtype.ext hp⟩
  intro u w
  induction w with
  | refl => exact ⟨1,by rw [map_one]; rfl⟩
  | tail _ edge ih =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨a,ha,b,hb,m⟩ := edge
    refine ⟨swap a b * p,?_⟩
    rw [map_mul,Perm.mul_apply]
    exact (swap_move _ ha hb).unique m

theorem lifts_subsetAction (Λ : Type*) (r : ℕ) :
    Lifts (fun s t : Subsets Λ r => Adj s.val t.val) Subtype.val := by
  classical
  intro s a ha b hb
  exact ⟨_,⟨a,ha,b,hb,swap_move s ha hb⟩,swap_move s ha hb⟩

/-- A distinct equivalent pair with a spare letter forces the universal relation. -/
theorem subsetAction_collapse [Fintype Λ] {B : Setoid (Subsets Λ r)}
    (stable : ∀ p s t, B.r s t → B.r (subsetAction Λ r p s) (subsetAction Λ r p t))
    {s t : Subsets Λ r} (st : B.r s t) (ne : s ≠ t) {v : Λ} (vs : v ∉ s.val)
    (vt : v ∉ t.val) : ∀ X Y, B.r X Y := by
  classical
  obtain ⟨u,hu,us⟩ := not_subset.mp (show ¬t.val ⊆ s.val from fun h =>
    ne (Subtype.ext (eq_of_subset_of_card_le h (s.prop.trans t.prop.symm).le).symm))
  have base : B.r t (subsetAction Λ r (swap u v) t) := by
    have h := stable (swap u v) s t st
    rw [swap_fixed s (iff_of_false us vs)] at h
    exact B.trans (B.symm st) h
  have cross {a b} (ha : a ∈ t.val) (hb : b ∉ t.val) :
      B.r t (subsetAction Λ r (swap a b) t) := by
    let g := swap u a * swap v b
    have fix : subsetAction Λ r g t = t := by
      unfold g
      rw [map_mul,Perm.mul_apply,
        swap_fixed t (iff_of_false vt hb),swap_fixed t (iff_of_true hu ha)]
    have gu : g u = a := by
      unfold g
      rw [Perm.mul_apply,
        supported_swap (mem_compl.mpr vt) (mem_compl.mpr hb) u (by simpa using hu),swap_apply_left]
    have gv : g v = b := by
      unfold g
      rw [Perm.mul_apply,swap_apply_left,supported_swap hu ha b hb]
    have h := stable g _ _ base
    rw [fix,← Perm.mul_apply,← map_mul,mul_swap_eq_swap_mul,gu,gv,map_mul,Perm.mul_apply,fix] at h
    exact h
  have each (a b : Λ) : B.r t (subsetAction Λ r (swap a b) t) := by
    by_cases ha : a ∈ t.val <;> by_cases hb : b ∈ t.val
    · rw [swap_fixed t (iff_of_true ha hb)]
      exact B.refl _
    · exact cross ha hb
    · rw [swap_comm]
      exact cross hb ha
    rw [swap_fixed t (iff_of_false ha hb)]
    exact B.refl _
  have all (p : Perm Λ) : B.r t (subsetAction Λ r p t) := by
    induction p using Perm.swap_induction_on' with
    | one => rw [map_one,Perm.one_apply]; exact B.refl _
    | mul_swap p a b _ ih =>
      rw [map_mul,Perm.mul_apply]
      exact B.trans ih (stable p _ _ (each a b))
  intro X Y
  obtain ⟨p,rfl⟩ := subset_transitive t X
  obtain ⟨q,rfl⟩ := subset_transitive t Y
  exact B.trans (B.symm (all p)) (all q)

/-- Strictly below the middle level there is a spare letter outside the
union of any two r-subsets. -/
theorem subsetAction_primitive [Fintype Λ] (hn : 2 * r < Fintype.card Λ) :
    Primitive (subsetAction Λ r) := by
  classical
  intro B stable
  by_cases trivial : ∀ s t, B.r s t → s = t
  · exact .inl trivial
  right
  push Not at trivial
  obtain ⟨s,t,st,ne⟩ := trivial
  have small := card_union_le s.val t.val
  rw [s.prop,t.prop] at small
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (s.val ∪ t.val)ᶜ.card by rw [card_compl]; omega)
  have vs : v ∉ s.val := fun h => mem_compl.mp hv (mem_union_left _ h)
  have vt : v ∉ t.val := fun h => mem_compl.mp hv (mem_union_right _ h)
  exact subsetAction_collapse stable st ne vs vt

theorem subsetAction_primitive_iff [Fintype Λ] (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) :
    Primitive (subsetAction Λ r) ↔ 2 * r < Fintype.card Λ := by
  refine ⟨fun hp => lt_of_le_of_ne hn ?_,subsetAction_primitive⟩
  obtain ⟨s,_,hs⟩ := exists_superset_card_eq (s := (∅ : Finset Λ))
    (show (∅ : Finset Λ).card ≤ r by simp) (show r ≤ Fintype.card Λ by omega)
  have : Nonempty (Subsets Λ r) := ⟨⟨s,hs⟩⟩
  exact (tracks_subsetAction Λ r).not_middle hp (lifts_subsetAction Λ r) Subtype.property hr

end ThreePlane.Exchange.Letters
