module

public import Schubert.Infinitesimal

@[expose] public section

/-!
# Disjoint entries in an affine chart

Extend prescribed velocities on the two selected matrices by zero
on every other coordinate. A single equation on all chart velocities
then restricts to a single equation on the pair of matrices.
-/

noncomputable section
namespace Schubert.Infinitesimal

variable {k K I J P Q σ τ E : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup E] [Module K E]

def pad (e : τ ↪ σ) (F : τ → E →ₗ[K] K) : E →ₗ[K] (σ → K) := by
  classical
  exact LinearMap.pi fun i => if h : ∃ j, e j = i then F h.choose else 0

theorem pad_at (e : τ ↪ σ) (F : τ → E →ₗ[K] K) (d : E) (j : τ) :
    pad e F d (e j) = F j d := by
  classical
  have h : ∃ l, e l = e j := ⟨j,rfl⟩
  simp only [pad, LinearMap.pi_apply, dite_eq_left h, e.injective h.choose_spec]

variable [DecidableEq J] [DecidableEq Q]

/-- Entry at the given row and column as a linear functional. -/
def entry (i : I) (j : J) : ((J → K) →ₗ[K] (I → K)) →ₗ[K] K where
  toFun M := M (Pi.single j 1) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two arbitrary blocks of distinct coordinates, including rectangular
matrices and blocks with no rows or columns. -/
theorem tangent_of_slots
    (coords : σ → K)
    (tang : ∃ L : (σ → K) →ₗ[K] K, ∀ d, L d = 0 →
      ∃ D : Derivation k K K, ∀ i, D (coords i) = d i)
    (e : ((I × J) ⊕ (P × Q)) ↪ σ)
    (M : (J → K) →ₗ[K] (I → K)) (N : (Q → K) →ₗ[K] (P → K))
    (hm : ∀ i j, coords (e (.inl (i,j))) = M (Pi.single j 1) i)
    (hn : ∀ p q, coords (e (.inr (p,q))) = N (Pi.single q 1) p) :
    TangentPair k M N := by
  obtain ⟨L,hL⟩ := tang
  let A := (J → K) →ₗ[K] (I → K)
  let B := (Q → K) →ₗ[K] (P → K)
  let F : ((I × J) ⊕ (P × Q)) → (A × B) →ₗ[K] K
    | .inl (i,j) => (entry i j).comp (LinearMap.fst K A B)
    | .inr (p,q) => (entry p q).comp (LinearMap.snd K A B)
  refine ⟨L.comp (pad e F), fun d hd => ?_⟩
  obtain ⟨D,hD⟩ := hL (pad e F d) hd
  refine ⟨D, fun i j => ?_, fun p q => ?_⟩
  · rw [← hm, hD, pad_at]
    rfl
  · rw [← hn, hD, pad_at]
    rfl

end Schubert.Infinitesimal
