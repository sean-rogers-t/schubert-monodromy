module

public import Schubert.Gauge
public import Schubert.Slice
public import Schubert.Slots

@[expose] public section

/-!
# Tangent motions in the normalized chart

Prescribe arbitrary variations of the two selected matrices, then remove
the pivot velocities. Keep only the free chart entries. At the generic
point of a divisor, a single linear equation on these velocities suffices
to realize both corrected matrices by a field derivation. The fixed entries
are constants, so their derivatives agree with the zero pivot velocities.
-/

namespace Schubert.Slice
open Stacked Framed Derivative Infinitesimal Gauge

variable {k K α β δ ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype β] [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}
  {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {p : ι → α} {q : ∀ i, Fin (Fintype.card β - a i) → β}

/-- One functional on the original pair of matrix variations controls the
simultaneous realizability of their normalized entries. -/
theorem motions (norm : Normalized v N p q)
    (prime : GenericDivisor k (coords v N extra p q)) (s : Finset ι) :
    ∃ L : (((s → K) →ₗ[K] (α → K)) ×
        ((β → K) →ₗ[K] (Rows s a (Fintype.card β) → K))) →ₗ[K] K,
    ∀ d, L d = 0 → ∃ D : Derivation k K K,
      Entries D (marks v s) (markFix v p s d.1) ∧
      Entries D (stack N s) (rowFix N q s d.2) := by
  let A := (s → K) →ₗ[K] (α → K)
  let B := (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K)
  let T := (α × s) ⊕ (Rows s a (Fintype.card β) × β)
  let e : T ↪ Labels α β ι δ a := slots a s
  let F : T → (A × B) →ₗ[K] K
    | .inl (r, i) => (Infinitesimal.entry r i).comp ((markFix v p s).comp (LinearMap.fst K A B))
    | .inr (z, r) => (Infinitesimal.entry z r).comp ((rowFix N q s).comp (LinearMap.snd K A B))
  let send : (A × B) →ₗ[K] (Index p q δ → K) :=
    LinearMap.pi fun j ↦ (LinearMap.proj j.val).comp (pad e F)
  obtain ⟨L, hL⟩ := prime.tangent
  refine ⟨L.comp send, fun d hd ↦ ?_⟩
  obtain ⟨D, hD⟩ := hL (send d) hd
  have onFree (z : T) (hz : Free p q (e z)) :
      D (coordinates v N extra (e z)) = F z d := by
    have derivative := hD ⟨e z, hz⟩
    change D (coordinates v N extra (e z)) = pad e F d (e z) at derivative
    exact derivative.trans (pad_at e F d z)
  refine ⟨D, ?_, ?_⟩
  · intro r i
    rw [marks_entry]
    by_cases hr : r = p i
    · subst r
      rw [norm.marks, D.map_one_eq_zero, markFix_pivot v p s norm.marks]
    · exact onFree (.inl (r, i)) hr
  · rintro ⟨i, j⟩ r
    by_cases free : ∀ l, r ≠ q i l
    · exact onFree (.inr (⟨i, j⟩, r)) free
    obtain ⟨l, he⟩ := not_forall.mp free
    have hr := not_not.mp he
    subst r
    rw [rowFix_pivot N q s norm.rows]
    change D (N i (Pi.single (q i l) 1) j) = 0
    rw [norm.rows]
    split <;> simp

end Schubert.Slice
