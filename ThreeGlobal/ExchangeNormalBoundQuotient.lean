module

public import ThreeGlobal.ExchangeNormalBoundLocal

/-!
# Normal quotients of full subset towers

A partition on which all point stabilizers act trivially has one or
two classes. The latter requires a two-letter outermost layer.
The acting group can be infinite and the action need not be faithful.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Intervals

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {xs : List (ℕ × ℕ)}
  {R : Setoid Ω}

/-- A quotient on which point stabilizers act trivially has degree at
most two. The only possible nontrivial part comes from the outer end. -/
theorem Tower.quotient_sizes (h : Tower π xs) (x : Ω) (inv : Invariant π R)
    (k : KillsStabilizers π R) :
    classSize R x = Nat.card Ω ∨
      classSize R x * 2 = Nat.card Ω ∧ xs.getLast? = some (2,1) := by
  induction h with
  | point one =>
    obtain ⟨p,hp⟩ := one
    exact .inl (classSize_full x (fun y => ((hp x).trans (hp y).symm) ▸ R.refl x))
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi stage ih =>
    by_cases le : fibers e ≤ R
    · have h := ih (e x).1 (stage.restrict_base inv (e x).2) (stage.kills_base k (e x).2)
      rw [reconstruct_above le (e x).2,classSize_above,Nat.card_congr e,Nat.card_prod,
        Nat.mul_comm (Nat.card I),subset_degree (Equiv.refl _)]
      rcases h with eq|⟨eq,last⟩
      · exact .inl (congrArg ((Fintype.card Λ).choose j * ·) eq)
      right
      refine ⟨by rw [Nat.mul_assoc,eq],?_⟩
      cases ys with
      | nil => cases last
      | cons b ys => exact last
    have single : Subsingleton I := by
      rcases subsingleton_or_nontrivial I with one|many
      · exact one
      exact (le (stage.kills_local subset_transitive k)).elim
    have few : ¬ 3 ≤ Fintype.card Λ := fun many => le (stage.kills_letters hi many k)
    have nil := prev.nil_of_point ⟨(e x).1,fun _ => Subsingleton.elim _ _⟩
    have t := Tower.layer prev lo hi stage
    have mem := (t.sizes_iff x _).mpr ⟨R,inv,rfl⟩
    have degree := t.degree
    rw [nil,show Fintype.card Λ = 2 by omega,show j = 1 by omega] at mem degree ⊢
    change Nat.card Ω = 2 at degree
    change classSize R x ∈ [1,2] at mem
    rcases List.mem_cons.mp mem with eq|m
    · exact .inr ⟨by rw [degree,eq],rfl⟩
    exact .inl ((List.mem_singleton.mp m).trans degree.symm)

/-- Exact alternatives for a normal subgroup containing a point
stabilizer. No finiteness assumption on the acting group is needed. -/
theorem Tower.normal_index (h : Tower π xs) (x : Ω) (H : Subgroup G)
    (c : Intervals.point π x ≤ H) (n : H.Normal) :
    H.index = 1 ∨ H.index = 2 ∧ xs.getLast? = some (2,1) := by
  have := h.full.nonempty
  have := h.full.finite
  have inv := rel_inv h.full.transitive c
  have eq := class_mul h.full.transitive inv x
  rw [block_rel] at eq
  have pos := Nat.pos_of_mul_pos_right (show 0 < classSize (relation h.full.transitive c) x *
      H.index from eq.symm ▸ Nat.card_pos)
  rcases h.quotient_sizes x inv (kills_of_normal h.full.transitive c n) with a|⟨b,last⟩
  · exact .inl (Nat.eq_of_mul_eq_mul_left pos (eq.trans (by rw [mul_one,a])))
  exact .inr ⟨Nat.eq_of_mul_eq_mul_left pos (eq.trans b.symm),last⟩

theorem Tower.normal_bound (h : Tower π xs) (x : Ω) (H : Subgroup G)
    (c : Intervals.point π x ≤ H) (n : H.Normal) : H.index ≤ 2 := by
  rcases h.normal_index x H c n with e|⟨e,_⟩ <;> omega

end ThreePlane.Exchange.Wreath
