module

public import ThreeGlobal.ExchangeRecoverSupport

/-!
# The intrinsic first partition of a full product
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Ω Q I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y} {S : Setoid Ω}

theorem Exact.supported [Nonempty I] [Nontrivial Y] (stage : Exact π q α e ⊥)
    (moves : ∀ x y, ∃ p, α p x = y) : Supported π (fibers e) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨x,y,ne⟩ := exists_pair_ne Y
  obtain ⟨p,hp⟩ := moves x y
  obtain ⟨g,m,fix⟩ := stage.isolate i p
  refine ⟨g,e.symm (i,x),?_,?_⟩
  · rw [m,hp]
    exact e.symm.injective.ne (fun h => ne (Prod.mk.inj h.symm).2)
  intro z h
  obtain ⟨⟨k,w⟩,rfl⟩ := e.symm.surjective z
  exact fibers_pair.mpr (Classical.byContradiction fun d => h (fix k d w))

variable {j : ℕ} {d : Ω ≃ I × Subsets Λ j} [Fintype Λ]

theorem Exact.bottom [Nonempty I] (stage : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Bottom π (fibers d) := by
  have := subset_nontrivial lo hi
  refine ⟨stage.transport.projects.pull (invariant_bot _),stage.supported subset_transitive,?_⟩
  rintro S inv ⟨g,x,m,inside⟩
  rcases stage.dichotomy trans subset_transitive inv with le|le
  · obtain ⟨⟨i,a⟩,rfl⟩ := d.symm.surjective x
    obtain ⟨δ,σ,_,hg⟩ := stage.forward g
    have rel := le (inside _ ((π g).injective.ne m))
    rw [(hg i).apply,fibers_pair] at rel
    have act (b : Subsets Λ j) : π g (d.symm (i,b)) =
        d.symm (i,subsetAction Λ j (σ i) b) := by rw [(hg i).apply,← rel]
    have h : Supported (subsetAction Λ j) (S.comap fun b => d.symm (i,b)) := by
      refine ⟨σ i,a,fun eq => m (by rw [act,eq]),fun b hb => inside _ ?_⟩
      rw [act]
      exact d.symm.injective.ne (fun e => hb (Prod.mk.inj e).2)
    have ind := subset_supported hi (stage.restrict_fiber inv i) h
    apply stage.compare_inside trans (stage.transport.projects.pull (invariant_bot _)) inv le_rfl i
    exact fun b c _ => ind b c
  exact le

end ThreePlane.Exchange.Wreath
