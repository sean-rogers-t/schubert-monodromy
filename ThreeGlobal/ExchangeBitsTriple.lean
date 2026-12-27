module

public import ThreeGlobal.ExchangeBitsOrbit
public import ThreeGlobal.ExchangeQueryMixed

/-!
# A triple of points sees at most one local orientation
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

/-- With a common parent, equal local coordinates allow simultaneous
transport on the entire fiber. -/
theorem common_parent (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (k : Coordinates (subsetAction Λ j) Johnson.dist c)
    (x y z : Ω) (xy : (e x).1 = (e y).1) (xz : (e x).1 = (e z).1)
    (u v : Isometries (stepNumber e w))
    (eq : c ((split a e u).1 (e x).1) = c ((split a e v).1 (e x).1)) :
    ThreeMoves π x y z u v := by
  obtain ⟨p,hp⟩ := (k.fibers _ _).mp eq
  obtain ⟨δ,hδ⟩ := a.tower.full.transitive ((split a e u).2.val (e x).1)
    ((split a e v).2.val (e x).1)
  obtain ⟨g,hg⟩ := s.backward δ (fun _ => p) (constant_bot _)
  have fix (t) (same : (e x).1 = (e t).1) : π g (u.val t) = v.val t := by
    apply e.injective
    rw [hg.apply,split_apply a e u,split_apply a e v,← same,hδ,hp]
  exact ⟨g,fix x rfl,fix y xy,fix z xz⟩

theorem triple_layer (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (k : Coordinates (subsetAction Λ j) Johnson.dist c) (small : Subsingleton C)
    (h : OnePerTriple q w b) : OnePerTriple π (stepNumber e w) (combine a e b c) := by
  intro x y z
  by_cases same : (e x).1 = (e y).1 ∧ (e x).1 = (e z).1
  · have common := common_parent a s k x y z same.1 same.2
    rcases isEmpty_or_nonempty C with no|nt
    · exact .inl fun u v => common u v (funext fun i => isEmptyElim i)
    obtain ⟨t⟩ := nt
    refine .inr ⟨.inr ((e x).1,t),fun u v eq => common u v ?_⟩
    funext i
    rw [small.elim i t]
    exact eq
  have up (u v : Isometries (stepNumber e w))
      (h₀ : ThreeMoves q (e x).1 (e y).1 (e z).1 (split a e u).2 (split a e v).2) :
      ThreeMoves π x y z u v :=
    s.mixed_triple u v _ _ (fun t => congrArg Prod.fst (split_apply a e u t))
      (fun t => congrArg Prod.fst (split_apply a e v t)) x y z same h₀
  rcases h (e x).1 (e y).1 (e z).1 with all|⟨i,hi⟩
  · exact .inl fun u v => up u v (all _ _)
  exact .inr ⟨.inl i,fun u v eq => up u v (hi _ _ eq)⟩

end Coordinates

end ThreePlane.Exchange.Wreath
