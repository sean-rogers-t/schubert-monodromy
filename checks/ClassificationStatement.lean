import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset

/-!
# Statement of the Grassmannian monodromy classification

This file imports only Mathlib. It defines the assertions to be checked.
The proofs are in ClassificationConsumer.lean.
-/

noncomputable section
namespace OrdinarySchubert

open Module Equiv

/-- Start on one point. At a step the action on the parents is Q and
every parent independently chooses a permutation of the letters.
The iff is equality of permutation images under the fixed labeling e. -/
inductive FullTower : {Ω : Type} → (Perm Ω → Prop) → Prop
  | point {Ω : Type} {A : Perm Ω → Prop} (one : ∃ x : Ω, ∀ y, y = x)
      (all : ∀ p, A p) : FullTower A
  | step {Ω I Λ : Type} [Fintype I] [Fintype Λ] {j : ℕ}
      {A : Perm Ω → Prop} {Q : Perm I → Prop}
      (old : FullTower Q) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
      (e : Ω ≃ I × {s : Finset Λ // s.card = j})
      (image : ∀ p, A p ↔ ∃ δ, Q δ ∧ ∃ σ : I → Perm Λ, ∀ x,
        (e (p x)).1 = δ (e x).1 ∧
        ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val) : FullTower A

variable (K ι : Type) [Field K] (n : ℕ)

/-- One variable for each strict lower entry of each labeled flag. -/
abbrev R := MvPolynomial {t : ι × Fin n × Fin n // t.2.1 < t.2.2} K
abbrev F := FractionRing (R K ι n)
abbrev E := AlgebraicClosure (F K ι n)
abbrev Aut := E K ι n ≃ₐ[F K ι n] E K ι n

def column (i : ι) (c r : Fin n) : E K ι n :=
  if h : c < r then algebraMap (R K ι n) (E K ι n) (MvPolynomial.X ⟨(i,c,r),h⟩)
  else if c = r then 1 else 0

variable {ι} {k : ℕ}

/-- Row j is indexed from zero, so the lower bound on dimension is j+1. -/
abbrev Planes (m : ℕ) (a : ι → Fin k → ℕ) :=
  {P : Submodule (E K ι n) (Fin n → E K ι n) //
    finrank (E K ι n) P = k ∧ ∀ (i : ι) (j : Fin k), j.val + 1 ≤
      finrank (E K ι n) ↥(P ⊓ Submodule.span (E K ι n)
        (column K ι n i '' {c : Fin n | c.val < m + (j.val + 1) - a i j}))}

variable {K n} {m : ℕ} {a : ι → Fin k → ℕ}

/-- A single field automorphism acts on every coordinate. -/
def Moves (g : Aut K ι n) (P Q : Planes K n m a) : Prop :=
  ∀ v, v ∈ P.val ↔ (fun l => g (v l)) ∈ Q.val

def Forward : Prop :=
  ∀ (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (n m k : ℕ) (a : ι → Fin k → ℕ),
    n = k + m → (∀ i, Antitone (a i)) → (∀ i j, a i j ≤ m) →
    (∑ i, ∑ j, a i j) = k*m →
    Finite (Planes K n m a) ∧
    (Nonempty (Planes K n m a) →
      FullTower (fun p : Perm (Planes K n m a) => ∃ g, ∀ P, Moves g P (p P)))

/-- One proper shape with nonempty partitions realizes the specified
permutations over every allowed field. The labeling may depend on K. -/
def Classification : Prop :=
  ∀ {Ω : Type} (A : Perm Ω → Prop), FullTower A ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j) = k * m ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        Nonempty (Planes K n m a) ∧
        ∃ e : Planes K n m a ≃ Ω,
          ∀ p, A p ↔ ∃ g, ∀ P, Moves g P (e.symm (p (e P)))

/-- A quantifier check for the step constructor. Every tuple of independent
letter permutations really gives a permutation of the points. The iff in
the constructor therefore requires every one of these choices to occur. -/
theorem every_choice {Ω I Λ : Type} [Fintype I] [Fintype Λ] {j : ℕ}
    (e : Ω ≃ I × {s : Finset Λ // s.card = j}) (δ : Perm I) (σ : I → Perm Λ) :
    ∃! p : Perm Ω, ∀ x, (e (p x)).1 = δ (e x).1 ∧
      ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val := by
  let f : Ω → Ω := fun x => e.symm (δ (e x).1,
    ⟨(e x).2.val.map (σ (e x).1).toEmbedding, by rw [Finset.card_map, (e x).2.property]⟩)
  have law (x : Ω) : (e (f x)).1 = δ (e x).1 ∧
      ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (f x)).2.val := by
    dsimp only [f]
    rw [apply_symm_apply]
    refine ⟨rfl, fun u => ?_⟩
    exact (Finset.mem_map' (σ (e x).1).toEmbedding).symm
  have inj : Function.Injective f := by
    intro x y h
    have b : (e x).1 = (e y).1 :=
      δ.injective (by rw [← (law x).1, ← (law y).1, h])
    refine e.injective (Prod.ext b (Subtype.ext (Finset.ext fun u => ?_)))
    rw [(law x).2 u, (law y).2 u, b, h]
  let : Finite Ω := Finite.of_equiv _ e.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), law, ?_⟩
  intro p hp
  apply Equiv.ext
  intro x
  change p x = f x
  refine e.injective (Prod.ext ((hp x).1.trans (law x).1.symm)
    (Subtype.ext (Finset.ext fun u => ?_)))
  obtain ⟨w,rfl⟩ := (σ (e x).1).surjective u
  exact ((hp x).2 w).symm.trans ((law x).2 w)

end OrdinarySchubert
