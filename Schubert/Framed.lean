module

public import Schubert.TwoEstimates
public import Schubert.Slots
public import Schubert.Height

@[expose] public section

/-!
# Prime divisors on the affine chart of marked vectors and equation frames

Use nonzero representatives of the marks, and frames of the equations
cutting out U i. The free entries of these two families are disjoint
coordinates. Extra coordinates can include the solution chart and graph
parameters. The open restrictions on representatives and frames impose
no polynomial equations here.

All statements below are at the function field of a height-one prime.
-/

noncomputable section
namespace Schubert.Framed
open Stacked Derivative Infinitesimal Support

variable {k K ι α β δ : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype β] [DecidableEq β]

/-- There are m - a i independent equation slots at input i. -/
abbrev Equations (K ι β : Type*) [Field K] [Fintype β] (a : ι → ℕ) :=
  ∀ i : ι, (β → K) →ₗ[K] (Fin (Fintype.card β - a i) → K)

/-- The two coordinate blocks and any additional parameters. -/
abbrev Labels (α β ι δ : Type*) [Fintype β] (a : ι → ℕ) :=
  ((α × ι) ⊕ ((Σ i : ι, Fin (Fintype.card β - a i)) × β)) ⊕ δ

variable {a : ι → ℕ}

def coordinates (v : ι → α → K) (N : Equations K ι β a) (extra : δ → K) :
    Labels α β ι δ a → K
  | .inl (.inl (r,i)) => v i r
  | .inl (.inr (⟨i,j⟩,q)) => N i (Pi.single q 1) j
  | .inr l => extra l

def stack (N : Equations K ι β a) (s : Finset ι) :
    (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2).comp (N r.1)

def slots (a : ι → ℕ) (s : Finset ι) :
    ((α × s) ⊕ (Rows s a (Fintype.card β) × β)) ↪ Labels α β ι δ a where
  toFun
    | .inl (r,i) => .inl (.inl (r,i.val))
    | .inr (⟨i,j⟩,q) => .inl (.inr (⟨i.val,j⟩,q))
  inj' := by
    rintro (⟨r,⟨i,hi⟩⟩ | ⟨⟨⟨i,hi⟩,j⟩,q⟩) (⟨t,⟨l,hl⟩⟩ | ⟨⟨⟨l,hl⟩,b⟩,z⟩) h
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    · simp at h
    · simp at h
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨⟨rfl,hj⟩,rfl⟩
      cases hj
      rfl

variable [DecidableEq ι] {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}

/-- Every subset, even one selected after reading a relation at the
generic point, enjoys the same joint tangent bound. -/
theorem tangent (prime : GenericDivisor k (coordinates v N extra)) (s : Finset ι) :
    TangentPair k (marks v s) (stack N s) := by
  apply tangent_of_slots _ prime.tangent (slots a s)
  · intro i j
    exact (marks_entry v s j i).symm
  · rintro ⟨i,j⟩ q
    rfl

variable [Fintype ι] [Fintype α]

/-- Both fields of DivisorBounds from a single height-one prime.
No assumption about the rank of the marks, the intersection of the
frame spaces, smoothness, finiteness of a Schubert fiber, or the
dimension of the relation space is used. -/
theorem divisorBounds (prime : GenericDivisor k (coordinates v N extra))
    (u : ι → β → K) {U : ι → Submodule K (β → K)}
    (eqs : ∀ i, U i = LinearMap.ker (N i)) :
    DivisorBounds U a v u (Fintype.card β) := by
  apply (tangent prime (active u)).bounds
  intro i x
  rw [eqs, LinearMap.mem_ker]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

end Schubert.Framed
