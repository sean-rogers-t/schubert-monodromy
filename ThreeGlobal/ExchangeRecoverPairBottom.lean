module

public import ThreeGlobal.ExchangeRecoverException

/-!
# Reading the bottom partition of a tower without the six-point level
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Ω Q I Λ : Type} [Group G] [Group Q] {π : G →* Perm Ω} {q : Q →* Perm I}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j} [Fintype Λ]

theorem Exact.pairBottom [Nonempty I] (stage : Exact π q (subsetAction Λ j) e ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (ok : (Fintype.card Λ,j) ≠ (4,2)) : PairBottom π (fibers e) := by
  have bot := stage.bottom trans lo hi
  refine ⟨bot.invariant,bot.supported.twins,?_⟩
  rintro S inv ⟨x,y,ne,r,a⟩
  rcases stage.dichotomy trans subset_transitive inv with le|le
  · obtain ⟨⟨i,s⟩,rfl⟩ := e.symm.surjective x
    obtain ⟨⟨k,t⟩,rfl⟩ := e.symm.surjective y
    obtain rfl := fibers_pair.mp (le r)
    let T := S.comap (fun u => e.symm (i,u))
    have twins : Twins (subsetAction Λ j) T := by
      refine ⟨s,t,fun eq => ne (eq ▸ rfl),r,?_⟩
      intro u nu
      have h := (stage.siblings trans (fibers_pair.mpr rfl) (fibers_pair.mpr rfl)).mp
        (a (e.symm (i,u)) nu)
      simpa only [e.apply_symm_apply] using h
    have all : ∀ u v, T.r u v :=
      Classical.byContradiction (fun proper =>
        ok (subset_twins hi (stage.restrict_fiber inv i) twins proper))
    apply stage.compare_inside trans bot.invariant inv le_rfl i
    exact fun b c _ => all b c
  exact le

end ThreePlane.Exchange.Wreath
