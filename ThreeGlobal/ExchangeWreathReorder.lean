module

public import ThreeGlobal.ExchangeWreathCoordinate

/-!
# Reordering a full tower at a primitive family

A primitive fiber with at least three points is exactly a last-level
fiber of the tower. The only proper nontrivial refinement of a last
level that can occur has classes of size two. Equality of the partitions
transfers independence without identifying abstract automorphisms of
the symmetric group.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q Ω I Λ Y : Type} [Group G] [Group Q] [Finite I]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y}

/-- A more general version in which the primitive fiber action is given
independently of any presentation by subsets. -/
theorem full_reorder_of_primitive [Nonempty Y]
    (three : ∀ a : Y, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (prim : Primitive α) (tr : Transport π q α e ⊥)
    (stab : ∀ i p, ∃ g, At π α e g i i p) (full : Full π) :
    Full q ∧ Exact π q α e ⊥ := by
  have inv : Invariant π (fibers e) := tr.projects.pull (invariant_bot q)
  have large : Large (fibers e) := fibers_large three
  have minimal := minimal_of_primitive full.transitive inv prim stab
  have chain := full.chain
  cases full with
  | point one =>
    obtain ⟨x,hx⟩ := one
    obtain ⟨y,_,_,_,ne,_⟩ := large x
    exact (ne (hx y).symm).elim
  | @layer _ _ H J L _ _ _ _ _ h k B d prev l size _ allowed old =>
    rw [allowed rfl] at old
    have : Nontrivial (Subsets L k) := subset_nontrivial l size
    have inv' : Invariant π (fibers d) := old.transport.projects.pull (invariant_bot h)
    have le : fibers e ≤ fibers d := by
      rcases chain _ _ inv inv' with le|le
      · exact le
      obtain ⟨a,b,ne⟩ := exists_pair_ne (Subsets L k)
      obtain ⟨i⟩ := prev.nonempty
      have rel : (fibers d).r (d.symm (i,a)) (d.symm (i,b)) := fibers_pair.mpr rfl
      exact minimal _ inv' _ _ (le rel) rel (fun u => ne (Prod.mk.inj (d.symm.injective u)).2)
    exact old.change_full (old.no_large_refinement size inv large le) tr stab prev

end ThreePlane.Exchange.Wreath

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

/-- Exact full action over the given fibers, in the original letter
coordinates. The degree bound also gives three distinct subset labels. -/
theorem full_reorder {G Ω I Λ : Type} [Group G] [Fintype I] [Fintype Λ] [Nonempty I]
    {π : G →* Perm Ω} {q : G →* Perm I} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}
    (lo : 1 ≤ j) (hi : 2*j < Fintype.card Λ) (size : 4 ≤ Fintype.card Λ)
    (tr : ∀ g, ∃ σ, Sends π q (subsetAction Λ j) e g g σ)
    (stab : ∀ i p, ∃ g, At π (subsetAction Λ j) e g i i p) (full : Full π) :
    Full q ∧ Exact π q (subsetAction Λ j) e ⊥ := by
  have := subset_nontrivial lo hi.le
  exact full_reorder_of_primitive (subset_three lo hi.le size) (subsetAction_primitive hi)
    (transport_self tr) stab full

end ThreePlane.Exchange.Wreath

