import checks.ClassificationStatement

/-!
# The partition algorithm, stated using only Mathlib and the raw flag definitions

An output list is indexed from the innermost layer. The parent action
has the remaining levels, and each parent has its own independent
letter permutation. In particular, recording just the degree or an
isomorphism of abstract groups would not satisfy this statement.
-/

noncomputable section
namespace OrdinarySchubert.Partitions

open Equiv

inductive Indexed : {Ω : Type} → (Perm Ω → Prop) → List (ℕ × ℕ) → Prop
  | point {Ω : Type} {A : Perm Ω → Prop} (one : ∃ x : Ω, ∀ y, y = x)
      (all : ∀ p, A p) : Indexed A []
  | step {Ω I Λ : Type} [Fintype I] [Fintype Λ] {j : ℕ}
      {A : Perm Ω → Prop} {Q : Perm I → Prop} {xs : List (ℕ × ℕ)}
      (old : Indexed Q xs) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
      (e : Ω ≃ I × {s : Finset Λ // s.card = j})
      (image : ∀ p, A p ↔ ∃ δ, Q δ ∧ ∃ σ : I → Perm Λ, ∀ x,
        (e (p x)).1 = δ (e x).1 ∧
        ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val) :
        Indexed A ((Fintype.card Λ,j) :: xs)

/-- Forgetting the level sizes gives exactly the previous full-tower notion. -/
theorem forget {Ω : Type} (A : Perm Ω → Prop) :
    (∃ xs, Indexed A xs) ↔ FullTower A := by
  constructor
  · rintro ⟨_,t⟩
    induction t with
    | point one all => exact .point one all
    | step _ lo hi e image ih => exact .step ih lo hi e image
  intro t
  induction t with
  | point one all => exact ⟨[],.point one all⟩
  | step _ lo hi e image ih =>
    obtain ⟨xs,prev⟩ := ih
    exact ⟨_,.step prev lo hi e image⟩

/-- Check the supplied lengths and area before padding missing rows with zeros. -/
def Fits (k m : ℕ) (l : List (List ℕ)) : Prop :=
  (∀ u ∈ l, u.length ≤ k ∧ (∀ v ∈ u, v ≤ m) ∧ u.Pairwise (· ≥ ·)) ∧
  (l.map List.sum).sum = k*m

def padded (k : ℕ) (l : List (List ℕ)) (i : Fin l.length) (j : Fin k) : ℕ :=
  (l.get i)[j.val]?.getD 0

abbrev Points (K : Type) [Field K] (k m : ℕ) (l : List (List ℕ)) :=
  Planes K (k+m) m (padded k l)

def Image (K : Type) [Field K] (k m : ℕ) (l : List (List ℕ))
    (p : Perm (Points K k m l)) : Prop :=
  ∃ g, ∀ P, Moves g P (p P)

/-- All constants of characteristic zero, no solution or degree input.
The result constructors are arguments so the checked theorem can
specialize to the actual executable and its actual return type. -/
def Correct {A D : Type}
    (algorithm : ℕ → ℕ → List (List ℕ) → A)
    (invalid : D → A) (zero : A) (positive : ℕ → List (ℕ × ℕ) → A) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (k m : ℕ) (l : List (List ℕ)),
    let result := algorithm k m l
    let X := Points K k m l
    ((∃ e, result = invalid e) ↔ ¬ Fits k m l) ∧
    (Fits k m l → Finite X) ∧
    (result = zero ↔ Fits k m l ∧ IsEmpty X) ∧
    (result = positive 1 [] ↔ Fits k m l ∧ ∃ P : X, ∀ Q, Q = P) ∧
    (∀ d xs, result = positive d xs ↔
      Fits k m l ∧ 0 < d ∧ Nat.card X = d ∧ Indexed (Image K k m l) xs) ∧
    (∀ d xs, result = positive d xs →
      d = (xs.map fun a => a.1.choose a.2).prod ∧
      (∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) ∧
      ∀ ys, Indexed (Image K k m l) ys ↔ ys = xs)

end OrdinarySchubert.Partitions
