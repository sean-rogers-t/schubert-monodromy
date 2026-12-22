module

public import Schubert.FrameDerivative
public import Schubert.FrameInputs
public import Schubert.Rigidity
public import Schubert.Hyperplane
public import Schubert.Differential

@[expose] public section

/-!
# Tangent directions of a divisor in the moving-frame source

The variables include the graph, the coefficients of the marked lines
in the input frames, and all lifts. In this chart there are no fixed
pivots. At an algebraic generic fiber in characteristic zero the
differential is injective on the tangent directions of the divisor.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix Framed Derivative

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype β] {a : ι → ℕ}

abbrev Extra (α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  (β × α) ⊕ (Σ i, Fin (Fintype.card β - a i)) ⊕
    (Σ i, α × Fin (Fintype.card β - a i))

abbrev SFrame (K α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  Source K α β (fun i => Fintype.card β - a i)

def extras (z : SFrame K α β a) : Extra α β a → K
  | .inl (r,t) => z.1.1 r t
  | .inr (.inl ⟨i,j⟩) => z.1.2 i j
  | .inr (.inr ⟨i,t,j⟩) => z.2.2.1 i t j

/-- Flatten the whole moving-frame chart, ordering the slots to agree
with the polynomial used in the prime-divisor calculation. -/
def entries : SFrame K α β a →ₗ[K] (Labels α β ι (Extra α β a) a → K) where
  toFun z
    | .inl (.inl (r,i)) => z.2.1 i r
    | .inl (.inr (⟨i,j⟩,r)) => z.2.2.2 i r j
    | .inr l => extras z l
  map_add' x y := by
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  map_smul' t x := by
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

theorem entries_injective : Function.Injective (entries (K := K) (α := α) (β := β) (a := a)) := by
  intro x y h
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext r t
    exact congrFun h (.inr (.inl (r,t)))
  · funext i j
    exact congrFun h (.inr (.inr (.inl ⟨i,j⟩)))
  · funext i r
    exact congrFun h (.inl (.inl (r,i)))
  · funext i
    ext t j
    exact congrFun h (.inr (.inr (.inr ⟨i,t,j⟩)))
  · funext i
    ext r j
    exact congrFun h (.inl (.inr (⟨i,j⟩,r)))

theorem entries_diff (D : Derivation k K K) (z : SFrame K α β a) (j) :
    entries (differentiate D z) j = D (entries z j) := by
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

variable [Fintype α]

/-- A function field algebraic over the target frame entries has no
nonzero vertical derivations in characteristic zero. -/
theorem transverse [CharZero K] (z : SFrame K α β a)
    (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K) :
    ∃ L : SFrame K α β a →ₗ[K] K,
      (∀ x, L x = 0 → differential z x = 0 → x = 0) ∧
      (∀ x, L x = 0 → ∃ D : Derivation k K K, differentiate D z = x) := by
  obtain ⟨F,hF⟩ := prime.tangent
  have liftD (x : SFrame K α β a) (hx : F (entries x) = 0) :
      ∃ D : Derivation k K K, differentiate D z = x := by
    obtain ⟨D,hD⟩ := hF _ hx
    exact ⟨D, entries_injective (funext fun j => (entries_diff D z j).trans (hD j))⟩
  refine ⟨F.comp entries, ?_, liftD⟩
  intro x hx hd
  obtain ⟨D,rfl⟩ := liftD x hx
  rw [differentiate_forget] at hd
  have h0 := rigid _ alg D (zero_entries D _ hd)
  apply entries_injective
  funext j
  rw [entries_diff, h0, map_zero]
  rfl

end Schubert.FrameMap
