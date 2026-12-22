module

public import Schubert.Framed

@[expose] public section

/-!
# Coordinates on a normalized chart

Choose a nonzero coordinate of each mark and a square pivot block of
each equation matrix. Scaling the marks and changing the equation bases
set these entries to one and the identity matrix, respectively. The
remaining coordinates are free. Substitution of the fixed entries in a
polynomial commutes with moving any one free entry.
-/

namespace Schubert.Slice

open Framed MvPolynomial

variable {K ι α β δ : Type*} [Field K] [Fintype β] {a : ι → ℕ}

/-- Entries left free by the choice of pivots. -/
def Free (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) :
    Labels α β ι δ a → Prop
  | .inl (.inl (r, i)) => r ≠ p i
  | .inl (.inr (⟨i, _⟩, r)) => ∀ j, r ≠ q i j
  | .inr _ => True

/-- The variables of the normalized chart. -/
abbrev Index (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) (δ : Type*) :=
  {l : Labels α β ι δ a // Free p q l}

variable [DecidableEq β]

instance decidableFree [DecidableEq α] (p : ι → α)
    (q : ∀ i, Fin (Fintype.card β - a i) → β) :
    DecidablePred (Free (δ := δ) p q) := by
  rintro ((⟨r, i⟩ | ⟨⟨i, l⟩, r⟩) | e) <;> unfold Free <;> infer_instance

/-- Expose the subtype equality test without a deeply nested instance search. -/
instance indexDecidableEq [DecidableEq α] [DecidableEq ι] [DecidableEq δ]
    (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) :
    DecidableEq (Index p q δ) :=
  @Subtype.instDecidableEq (Labels α β ι δ a) (Free p q) inferInstance

/-- Read only the free coordinates of a framed point. -/
def coords (v : ι → α → K) (N : Equations K ι β a) (extra : δ → K)
    (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) : Index p q δ → K :=
  fun l => coordinates v N extra l.val

/-- Each mark has a chosen entry equal to one. The pivot columns of
each equation matrix form the identity. -/
structure Normalized (v : ι → α → K) (N : Equations K ι β a)
    (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) : Prop where
  marks : ∀ i, v i (p i) = 1
  rows : ∀ i j l, N i (Pi.single (q i j) 1) l = if l = j then 1 else 0

variable {v : ι → α → K} {N : Equations K ι β a} {p : ι → α}
  {q : ∀ i, Fin (Fintype.card β - a i) → β}

/-- Identity columns necessarily have distinct pivot positions. -/
theorem Normalized.injective (norm : Normalized v N p q) (i : ι) :
    Function.Injective (q i) := by
  intro j l h
  by_contra hne
  have he := norm.rows i j j
  rw [h, norm.rows, ite_eq_right hne, ite_eq_left rfl] at he
  exact zero_ne_one he

/-- Lifting a target vector on the pivot columns proves surjectivity. -/
theorem Normalized.surj (norm : Normalized v N p q) (i : ι) :
    Function.Surjective (N i) := by
  intro y
  refine ⟨∑ j, y j • (Pi.single (q i j) 1 : β → K), ?_⟩
  funext l
  simp [map_sum, Finset.sum_apply, norm.rows, mul_ite]

/-- A free variable or the constant assigned at its pivot position. -/
noncomputable def entry (k : Type*) [Field k] (p : ι → α)
    (q : ∀ i, Fin (Fintype.card β - a i) → β) (δ : Type*) (l : Labels α β ι δ a) :
    MvPolynomial (Index p q δ) k := by
  classical
  exact if h : Free p q l then X ⟨l, h⟩ else
    match l with
    | .inl (.inl _) => 1
    | .inl (.inr (⟨i, j⟩, r)) => if r = q i j then 1 else 0
    | .inr _ => 0

/-- Substitute the fixed pivot values and retain the other indeterminates. -/
noncomputable def restrict (k : Type*) [Field k] (p : ι → α)
    (q : ∀ i, Fin (Fintype.card β - a i) → β) (δ : Type*) :
    MvPolynomial (Labels α β ι δ a) k →ₐ[k] MvPolynomial (Index p q δ) k :=
  aeval (entry k p q δ)

variable {k : Type*} [Field k] [Algebra k K]

private theorem eval_of_agree (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)
    (base : Labels α β ι δ a → K)
    (hw : ∀ i, base (.inl (.inl (p i, i))) = 1)
    (hq : ∀ i j l, base (.inl (.inr (⟨i, l⟩, q i j))) = if l = j then 1 else 0)
    (P : MvPolynomial (Labels α β ι δ a) k)
    (z : Index p q δ → K) (w : Labels α β ι δ a → K)
    (free : ∀ i, z i = w i.val)
    (fixed : ∀ l, ¬ Free p q l → w l = base l) :
    aeval z (restrict k p q δ P) = aeval w P := by
  have agree : (fun l => aeval z (entry k p q δ l)) = w := by
    funext l
    unfold entry
    by_cases h : Free p q l
    · rw [dite_eq_left h, aeval_X, free]
    rw [dite_eq_right h, fixed l h]
    rcases l with ((⟨r, i⟩ | ⟨⟨i, m⟩, r⟩) | e)
    · change ¬ r ≠ p i at h
      have hr := not_not.mp h
      subst r
      simp [hw]
    · change ¬ ∀ j, r ≠ q i j at h
      obtain ⟨j, hj⟩ := not_forall.mp h
      have he := not_not.mp hj
      subst r
      by_cases hm : m = j
      · subst m
        simp [hq]
      · have hne : q i j ≠ q i m := by
          intro hsame
          have hentry := hq i j m
          rw [hsame, hq, ite_eq_left rfl, ite_eq_right hm] at hentry
          exact one_ne_zero hentry
        simp [hq, hm, hne]
    · exact (h trivial).elim
  rw [restrict, comp_aeval_apply, agree]

/-- The pivot identities alone suffice to evaluate the restricted polynomial.
This form also applies to a tuple of rational functions. -/
theorem eval_of_pivots (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)
    (w : Labels α β ι δ a → K)
    (hw : ∀ i, w (.inl (.inl (p i, i))) = 1)
    (hq : ∀ i j l, w (.inl (.inr (⟨i, l⟩, q i j))) = if l = j then 1 else 0)
    (P : MvPolynomial (Labels α β ι δ a) k) :
    aeval (fun i : Index p q δ => w i.val) (restrict k p q δ P) = aeval w P :=
  eval_of_agree p q w hw hq P _ _ (fun _ => rfl) (fun _ _ => rfl)

/-- Restricting a polynomial preserves its value at a normalized point. -/
theorem Normalized.eval (norm : Normalized v N p q) (extra : δ → K)
    (P : MvPolynomial (Labels α β ι δ a) k) :
    aeval (coords v N extra p q) (restrict k p q δ P) =
      aeval (coordinates v N extra) P :=
  eval_of_pivots p q (coordinates v N extra) norm.marks norm.rows P

/-- Changing a free entry has the same effect before and after restriction. -/
theorem Normalized.eval_update [DecidableEq α] [DecidableEq ι] [DecidableEq δ]
    (norm : Normalized v N p q) (extra : δ → K)
    (P : MvPolynomial (Labels α β ι δ a) k) (j : Index p q δ) (t : K) :
    aeval (Function.update (coords v N extra p q) j t) (restrict k p q δ P) =
      aeval (Function.update (coordinates v N extra) j.val t) P := by
  apply eval_of_agree p q (coordinates v N extra) norm.marks norm.rows P
  · intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self, Function.update_self]
    · have hval : i.val ≠ j.val := fun e => hi (Subtype.ext e)
      rw [Function.update_of_ne hi, Function.update_of_ne hval]
      rfl
  · intro l hl
    have hne : l ≠ j.val := by
      rintro rfl
      exact hl j.property
    rw [Function.update_of_ne hne]

end Schubert.Slice
