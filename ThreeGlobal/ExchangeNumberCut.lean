module

public import ThreeGlobal.ExchangeNumberOrbit

/-!
# Recovering the tail of a numbering along a prescribed full layer

The new coordinates need only agree on the bottom partition. No
identification of arbitrary bijections of individual subset fibers is
used.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

/-- Discard precisely the numbers internal to the prescribed family.
Zero steps are permitted when the map is a bijection. -/
structure CutNumber (z : Ω → Ω → ℕ) (v : Ω → I) (j : ℕ) (w : I → I → ℕ) : Prop where
  same : ∀ x y, z x y ≤ j ↔ v x = v y
  across : ∀ x y, v x ≠ v y → z x y = j + w (v x) (v y)

theorem Numbering.remove_layer [Fintype I] [Fintype Λ]
    (a : Numbering π xs z) (full : Full q)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (s : Exact π q (subsetAction Λ j) e ⊥) :
    ∃ ys w, Numbering q ys w ∧ offDiagonal xs = j + offDiagonal ys ∧
      CutNumber z (fun X => (e X).1) j w := by
  have := full.nonempty
  have := subset_nontrivial lo hi
  have bot := s.bottom full.transitive lo hi
  obtain ⟨ys,b⟩ := full.tower
  have eq := a.tower.unique (.layer b lo hi s)
  cases a with
  | point => contradiction
  | @layer _ _ Q' I' Λ' _ _ _ _ _ p k d ts w prev l h old =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    obtain rfl : k = j := (Prod.mk.inj head).2
    subst ts
    have := prev.tower.full.nonempty
    have := subset_nontrivial l h
    have match' := (old.bottom prev.tower.full.transitive l h).unique bot
    obtain ⟨f,hf⟩ := equiv_of_fibers match'
    have same := same_base hf old.transport.projects s.transport.projects
    refine ⟨ys,_,prev.transfer same,rfl,?_,?_⟩
    · intro x y
      rw [step_le_iff prev,← hf x,← hf y,f.injective.eq_iff]
    intro x y ne
    change (e x).1 ≠ (e y).1 at ne
    rw [← hf x,← hf y,f.symm_apply_apply,f.symm_apply_apply,stepNumber,
      ite_eq_right (mt (congrArg f) (by rwa [hf,hf]))]

theorem Numbering.remove_step {v : Ω → I} {q : G →* Perm I} [Fintype I] [Fintype Λ]
    (a : Numbering π xs z) (full : Full q) (j : ℕ) (hi : 2*j ≤ Fintype.card Λ)
    (eq : ∀ g X, v (π g X) = q g (v X))
    (alt : (j = 1 ∧ Function.Bijective v) ∨
      (2 ≤ j ∧ ∃ f : Ω ≃ I × Subsets Λ (j-1),
        (∀ X, (f X).1 = v X) ∧ Exact π q (subsetAction Λ (j-1)) f ⊥)) :
    ∃ ys w, Numbering q ys w ∧ offDiagonal xs = j-1 + offDiagonal ys ∧
      CutNumber z v (j-1) w := by
  rcases alt with ⟨rfl,b⟩|⟨lo,f,hf,s⟩
  · let c := Equiv.ofBijective v b
    have same : SameAction π q c := SameAction.of_equivariant eq
    refine ⟨xs,_,a.transfer same,(Nat.zero_add _).symm,?_,?_⟩
    · intro x y
      rw [show (1:ℕ)-1 = 0 from rfl,Nat.le_zero,a.zero,b.injective.eq_iff]
    intro x y _
    change z x y = 0 + z (c.symm (c x)) (c.symm (c y))
    rw [Nat.zero_add,c.symm_apply_apply,c.symm_apply_apply]
  rw [← funext hf]
  exact a.remove_layer full (by omega) (by omega) s

end ThreePlane.Exchange.Wreath
