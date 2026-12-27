module

public import ThreeGlobal.ExchangeWreathUniform

/-!
# Synchronized reordering and lifting to another subset size

For each primitive family of subsets, a change of letter coordinates
puts the exact action in synchronized form. The same change of letters
works on any other subset size with the same transports.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q Ω Ψ I Λ Y Z : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : Q →* Perm I}
  {α : Perm Λ →* Perm Y} {β : Perm Λ →* Perm Z} {j k : ℕ}

theorem Coupled.renumber {e : Ω ≃ I × Y} {d : Ψ ≃ I × Z}
    (u : Coupled π ρ q α β e d) (p : I → Perm Λ) :
    Coupled π ρ q α β (renumber α e p) (renumber β d p) := by
  intro g
  obtain ⟨δ,σ,s,t⟩ := u g
  exact ⟨δ,change p (q δ) σ,fun i => (s i).renumber p,fun i => (t i).renumber p⟩

variable [Nonempty I]

theorem recursive_reorder_of_primitive [Nonempty Y] {e : Ω ≃ I × Y}
    (three : ∀ a : Y, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (prim : Primitive α) (tr : Transport π q α e ⊥)
    (stab : ∀ i p, ∃ g, At π α e g i i p) (rec : Recursive π) :
    Recursive q ∧ ∃ (B : Setoid I) (p : I → Perm Λ),
      Invariant q B ∧ Exact π q α (renumber α e p) B := by
  have inv : Invariant π (fibers e) := tr.projects.pull (invariant_bot q)
  have minimal := minimal_of_primitive rec.transitive inv prim stab
  obtain ⟨H,J,A,_,_,_,h,k,C,d,prev,lo,hi,hc,old,eq⟩ :=
    rec.arrange inv minimal (fibers_large three)
  have := subset_nontrivial lo hi
  obtain ⟨a,ha⟩ := equiv_of_fibers eq
  have same := same_base ha tr.projects old.transport.projects
  obtain ⟨p,c,uniform⟩ := old.uniform ha prev.transitive tr
  have fiber := old.same_fiber uniform (tr.renumber p) (renumber_stabilizers stab p)
  exact ⟨prev.transfer same.symm,_,p,invariant_of_same same hc,
    old.uniform_change uniform same fiber⟩

variable [Fintype Λ] {e : Ω ≃ I × Subsets Λ j} {d : Ψ ≃ I × Subsets Λ k}

/-- Reordering, with an explicit choice of letter identifications in the
synchronized classes. -/
theorem recursive_reorder (lo : 1 ≤ j) (hi : 2*j < Fintype.card Λ)
    (size : 4 ≤ Fintype.card Λ) (tr : Transport π q (subsetAction Λ j) e ⊥)
    (stab : ∀ i p, ∃ g, At π (subsetAction Λ j) e g i i p) (rec : Recursive π) :
    Recursive q ∧ ∃ (B : Setoid I) (p : I → Perm Λ),
      Invariant q B ∧ Exact π q (subsetAction Λ j) (renumber (subsetAction Λ j) e p) B := by
  have := subset_nontrivial lo hi.le
  exact recursive_reorder_of_primitive (subset_three lo hi.le size)
    (subsetAction_primitive hi) tr stab rec

/-- Transfer the recursive conclusion to a second action, including the
middle subset level. The original level must be primitive. -/
theorem recursive_lift [Fintype I] (lo : 1 ≤ j) (hi : 2*j < Fintype.card Λ)
    (size : 4 ≤ Fintype.card Λ) (low : 1 ≤ k) (high : 2*k ≤ Fintype.card Λ)
    (tr : Transport π q (subsetAction Λ j) e ⊥)
    (stab : ∀ i p, ∃ g, At π (subsetAction Λ j) e g i i p)
    (u : Coupled π ρ q (subsetAction Λ j) (subsetAction Λ k) e d)
    (rec : Recursive π) : Recursive ρ := by
  obtain ⟨prev,B,p,inv,stage⟩ := recursive_reorder lo hi size tr stab rec
  exact Recursive.layer prev low high inv (stage.lift_subsets (u.renumber p) lo (by omega))

end ThreePlane.Exchange.Wreath

