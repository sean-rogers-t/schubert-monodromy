module

public import ThreeGlobal.ExchangeBitsCombine

/-!
# Equality of bits detects simultaneous transport of all labels
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

namespace Coordinates

variable [Fintype Λ] [Nonempty (Subsets Λ j)]
    {b : Isometries w → B → Bool} {c : Choices Λ j → C → Bool}

theorem letters (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (h : Coordinates q w b) (k : Coordinates (subsetAction Λ j) Johnson.dist c)
    (p v : Isometries (stepNumber e w)) (same : combine a e b c p = combine a e b c v) :
    ∃ g, ∀ x, π g (p.val x) = v.val x := by
  obtain ⟨hp,hl⟩ := (combine_eq a e b c p v).mp same
  obtain ⟨δ,hδ⟩ := (h.fibers _ _).mp hp
  choose ξ act using fun i => (k.fibers _ _).mp (hl i)
  let σ : I → Perm Λ := ξ ∘ (split a e p).2.val.symm
  obtain ⟨g,hg⟩ := s.backward δ σ (constant_bot σ)
  refine ⟨g,fun x => e.injective ?_⟩
  rw [hg.apply,split_apply a e p,split_apply a e v,hδ]
  simp only [σ,Function.comp_apply,Equiv.symm_apply_apply,act]

theorem equal_of_action (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (h : Coordinates q w b) (k : Coordinates (subsetAction Λ j) Johnson.dist c)
    (p v : Isometries (stepNumber e w)) (g : G) (move : ∀ x, π g (p.val x) = v.val x) :
    combine a e b c p = combine a e b c v := by
  obtain ⟨δ,σ,_,hσ⟩ := s.forward g
  have decomp (i) (x : Subsets Λ j) :
      q δ ((split a e p).2.val i) = (split a e v).2.val i ∧
      subsetAction Λ j (σ ((split a e p).2.val i)) (((split a e p).1 i).val x) =
        ((split a e v).1 i).val x := by
    have eq := congrArg e (move (e.symm (i,x)))
    rw [hσ.apply,split_apply a e p,split_apply a e v,e.apply_symm_apply] at eq
    exact Prod.mk.inj eq
  obtain ⟨x⟩ := (inferInstance : Nonempty (Subsets Λ j))
  refine (combine_eq _ _ _ _ _ _).mpr ⟨(h.fibers _ _).mpr ⟨δ,fun i => (decomp i x).1⟩,?_⟩
  intro i
  exact (k.fibers _ _).mpr ⟨_,fun y => (decomp i y).2⟩

theorem layer (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (h : Coordinates q w b) (k : Coordinates (subsetAction Λ j) Johnson.dist c) :
    Coordinates π (stepNumber e w) (combine a e b c) :=
  ⟨combine_onto a e h k,fun p v => ⟨letters a s h k p v,by
    rintro ⟨g,hg⟩
    exact equal_of_action a s h k p v g hg⟩⟩

end Coordinates

end ThreePlane.Exchange.Wreath
