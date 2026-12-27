module

public import ThreeGlobal.ExchangeObserveConjugate

/-!
# Testing dependence on an arbitrary perturbation

The opposite point is allowed its full conjugacy orbit. Only the
generic tested block is fixed under these automorphisms.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}


open MvPolynomial ThreePlane.Cover

theorem evaluated_coefficient {S : Type} (u : J ≃ S ⊕ T) (x : S → L)
    (p : MvPolynomial J K) (i : T →₀ ℕ) :
    (plug K u x p).coeff i = aeval x ((separate u X p).coeff i) := by
  have hx : aeval (R := K) x ∘ X = x := funext (aeval_X x)
  rw [← separate_val u X p hx,coeff_map,coeff_map,chart_val]

theorem support_substitution {S : Type} (u : J ≃ S ⊕ T) {x : S → L} (p : MvPolynomial J K)
    (free : AlgebraicIndependent K x) (x' : S → L) :
    (plug K u x' p).support ⊆ (plug K u x p).support := by
  intro i hi
  rw [MvPolynomial.mem_support_iff,evaluated_coefficient] at hi ⊢
  intro bad
  have z := algebraicIndependent_iff_injective_aeval.mp free (bad.trans (map_zero _).symm)
  exact hi (by rw [z,map_zero])

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {M N : Family a L}
  {y : T → L}

/-- The entire orbit of the opposite point must be tested against the
same new block `N`. That block need not be rational over the old one. -/
theorem MixedAt.compare [CharZero K] [IsAlgClosed L] (m : MixedAt e p M y)
    (free : AlgebraicIndependent K (values M))
    (z : ∀ τ : L ≃ₐ[K] L, twist τ M = M → eval (τ ∘ y) (plug K e (values N) p) = 0) :
    Minors (plug K e (values M) p) (plug K e (values N) p) := by
  obtain ⟨f,hf⟩ := lifted (x := values M) e p
  apply conjugate_minors (relative_ideal e m.relation hf) hf m.nonzero
    (support_substitution e p free _)
  intro τ
  apply z (τ.restrictScalars K)
  funext b
  ext i j
  exact τ.commutes (fieldEntries K (values M) ⟨b,i,j⟩)

end ThreePlane.Exchange.Obstruction
