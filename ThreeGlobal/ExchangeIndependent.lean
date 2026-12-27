module

public import ThreeGlobal.ExchangeIndependentFactors

/-!
# Independent automorphisms on separate coordinates

Extend the second family to a transcendence basis over the first one.
Multiplication of the two relative algebraic closures and multiplication
after applying the specified automorphism to the first factor both embed
their tensor product in the ambient field. Extending the identification
of these two images gives the desired automorphism.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

namespace Independent

open Set TensorProduct

variable {K L A B : Type*} [Field K] [Field L] [Algebra K L]
  {x : A → L} {y : B → L}

theorem reverse (hi : AlgebraicIndependent K (Sum.elim x y)) :
    AlgebraicIndependent K (Sum.elim y x) := by
  have h := hi.comp (Equiv.sumComm B A) (Equiv.sumComm B A).injective
  rwa [show Sum.elim x y ∘ Equiv.sumComm B A = Sum.elim y x by funext i; cases i <;> rfl] at h

/-- Multiply after acting on the first factor. -/
def evaluation (x : A → L) (y : B → L) (σ : L ≃ₐ[K] L) :
    (closure K x ⊗[K] closure K y) →ₐ[K] L :=
  Algebra.TensorProduct.lift (σ.toAlgHom.comp (closure K x).val) (closure K y).val
    (fun _ _ => Commute.all _ _)

theorem evaluation_tmul (σ : L ≃ₐ[K] L) (a : closure K x) (b : closure K y) :
    evaluation x y σ (a ⊗ₜ[K] b) = σ a.val * b.val := by
  rw [evaluation,Algebra.TensorProduct.lift_tmul]
  rfl

theorem evaluation_embedding [IsAlgClosed K] (hx : AlgebraicIndependent K x)
    (hy : IsTranscendenceBasis (Algebra.adjoin K (range x)) y)
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, σ (x i) = x i) :
    Function.Injective (evaluation x y σ) ∧ Algebra.IsAlgebraic (evaluation x y σ).range L := by
  have : NoZeroDivisors (closure K x ⊗[K] closure K y) := noZeroDivisors
  have eq : (fun i => evaluation x y σ (tensorCoords K x y i)) = Sum.elim x y := by
    funext i
    cases i with
    | inl a => simp [tensorCoords,evaluation_tmul,coord,hσ]
    | inr b => simp [tensorCoords,evaluation_tmul,coord]
  constructor
  · refine embedding_of_coordinates _ (tensorCoords K x y) ?_ (tensor_algebraic K x y)
    rw [eq]
    exact reverse (hx.sumElim hy.1)
  exact algebraic_over_image hy (fun i => ⟨tensorCoords K x y (.inl i),congrFun eq (.inl i)⟩)
    (fun j => ⟨tensorCoords K x y (.inr j),congrFun eq (.inr j)⟩)

theorem basis_action [IsAlgClosed K] [IsAlgClosed L] (hx : AlgebraicIndependent K x)
    (hy : IsTranscendenceBasis (Algebra.adjoin K (range x)) y)
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, σ (x i) = x i) :
    ∃ τ : L ≃ₐ[K] L, (∀ z : L, IsAlgebraic (Algebra.adjoin K (range x)) z → τ z = σ z) ∧
      ∀ z : L, IsAlgebraic (Algebra.adjoin K (range y)) z → τ z = z := by
  obtain ⟨hf,af⟩ := evaluation_embedding hx hy (AlgEquiv.refl : L ≃ₐ[K] L) (fun _ => rfl)
  obtain ⟨hg,ag⟩ := evaluation_embedding hx hy σ hσ
  obtain ⟨τ,hτ⟩ := extend_embeddings hf hg af ag
  refine ⟨τ,fun z hz => ?_,fun z hz => ?_⟩
  · let t : closure K x := ⟨z,hz⟩
    simpa [evaluation_tmul,t] using
      hτ (t ⊗ₜ[K] (1 : closure K y))
  · let t : closure K y := ⟨z,hz⟩
    simpa [evaluation_tmul,t] using
      hτ ((1 : closure K x) ⊗ₜ[K] t)

end Independent

/-- Apply σ on all elements algebraic over the first family and the identity
on all elements algebraic over the second family. The ambient field may
have additional transcendence over their joint field of definition. -/
theorem independent_action {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Finite A] [Finite B]
    {x : A → L} {y : B → L} (hi : AlgebraicIndependent K (Sum.elim x y))
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, σ (x i) = x i) :
    ∃ τ : L ≃ₐ[K] L, (∀ z : L, IsAlgebraic (Algebra.adjoin K (Set.range x)) z → τ z = σ z) ∧
      (∀ z : L, IsAlgebraic (Algebra.adjoin K (Set.range y)) z → τ z = z) := by
  obtain ⟨hx,hy⟩ := AlgebraicIndependent.sumElim_iff.mp (Independent.reverse hi)
  obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn (Algebra.adjoin K (Set.range x)) id (Set.range y)
      from hy.to_subtype_range)
  obtain ⟨τ,hτ,hfix⟩ := Independent.basis_action hx ht σ hσ
  refine ⟨τ,hτ,fun z hz => hfix z (Independent.algebraic_mono (Algebra.adjoin_mono ?_) hz)⟩
  exact fun u hu => ⟨⟨u,hs hu⟩,rfl⟩

end ThreePlane.Exchange
