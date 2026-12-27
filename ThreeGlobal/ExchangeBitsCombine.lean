module

public import ThreeGlobal.ExchangeBitsLocal

/-!
# Coordinates of a full imprimitive action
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

/-- Each test can depend on at most one bit. A constant test is allowed
even when the index type is empty. -/
def OneRelation {D : Type} (b : D → B → Bool) (R : D → D → Prop) : Prop :=
  (∀ p q, R p q) ∨ ∃ i, ∀ p q, b p i = b q i → R p q

def ThreeMoves (π : G →* Perm Ω) (x y v : Ω) (p q : Isometries z) : Prop :=
  ∃ g, π g (p.val x) = q.val x ∧ π g (p.val y) = q.val y ∧ π g (p.val v) = q.val v

def OnePerTriple (π : G →* Perm Ω) (z : Ω → Ω → ℕ) (b : Isometries z → B → Bool) : Prop :=
  ∀ x y v, OneRelation b (ThreeMoves π x y v)

namespace Coordinates

variable [Fintype Λ] [Nonempty (Subsets Λ j)]

abbrev Choices (Λ : Type) (j : ℕ) := Isometries (@Johnson.dist Λ _ j)

/-- The decomposition is indexed by the *source* parent. -/
def split (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) :
    Isometries (stepNumber e w) ≃ (I → Choices Λ j) × Isometries w :=
  (Equiv.ofBijective _ ⟨Isometries.assemble_injective e,
    Isometries.assemble_surjective a e⟩).symm

theorem split_apply (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (p : Isometries (stepNumber e w)) (x : Ω) :
    e (p.val x) = ((split a e p).2.val (e x).1, ((split a e p).1 (e x).1).val (e x).2) := by
  obtain ⟨l,rfl⟩ := (split a e).symm.surjective p
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  rw [(split a e).apply_symm_apply,e.apply_symm_apply]
  exact Isometries.assemble_apply e l.1 l.2 i y

variable {a : Numbering q xs w} {b : Isometries w → B → Bool}
  {c : Choices Λ j → C → Bool}

def combine (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (b : Isometries w → B → Bool) (c : Choices Λ j → C → Bool)
    (p : Isometries (stepNumber e w)) : B ⊕ I × C → Bool :=
  Sum.elim (b (split a e p).2) (fun x => c ((split a e p).1 x.1) x.2)

theorem combine_onto (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (h : Coordinates q w b) (k : Coordinates (subsetAction Λ j) Johnson.dist c) :
    Function.Surjective (combine a e b c) := by
  intro f
  obtain ⟨p,hp⟩ := h.onto fun i => f (.inl i)
  choose l hl using fun i : I => k.onto fun j => f (.inr (i,j))
  refine ⟨(split a e).symm (l,p),?_⟩
  funext x
  unfold combine
  rw [(split a e).apply_symm_apply]
  rcases x with i|⟨i,u⟩
  · exact congrFun hp i
  exact congrFun (hl i) u

theorem combine_eq (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (b : Isometries w → B → Bool) (c : Choices Λ j → C → Bool)
    (p v : Isometries (stepNumber e w)) :
    combine a e b c p = combine a e b c v ↔
    b (split a e p).2 = b (split a e v).2 ∧
      ∀ i, c ((split a e p).1 i) = c ((split a e v).1 i) := by
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),
      fun i => funext fun j => congrFun h (.inr (i,j))⟩
  rintro ⟨h,k⟩
  funext x
  rcases x with i|⟨i,j⟩
  · exact congrFun h i
  exact congrFun (k i) j

end Coordinates

end ThreePlane.Exchange.Wreath
