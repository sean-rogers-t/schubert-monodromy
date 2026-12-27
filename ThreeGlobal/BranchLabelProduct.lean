module

public import ThreeGlobal.BranchLabelDivisor

/-!
# Products of incidences and independently chosen coordinate projections
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


open Branch

variable {I' J' A A' : Type}

def product (b : I → MvPolynomial J K) (c : I' → MvPolynomial J' K) :
    I ⊕ I' → MvPolynomial (J ⊕ J') K :=
  Sum.elim (rename Sum.inl ∘ b) (rename Sum.inr ∘ c)

theorem product_eval (b : I → MvPolynomial J K) (c : I' → MvPolynomial J' K)
    (x : J ⊕ J' → L) :
    aeval x ∘ product b c =
      Sum.elim (aeval (x ∘ Sum.inl) ∘ b) (aeval (x ∘ Sum.inr) ∘ c) := by
  funext i
  cases i <;> simp only [product, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, aeval_rename]

/-- A coordinate projection which can be kept at the common start of
both paths, with unchanged reduction. -/
structure Supported (b : I → MvPolynomial J K) (j ρ : R →ₐ[K] L) (s : A → J) : Prop where
  inj : Function.Injective s
  path : ∀ x y : J → R, aeval (j ∘ x) ∘ b = aeval (j ∘ y) ∘ b → ρ ∘ x = ρ ∘ y →
    ∃ z, Parallel b (j ∘ x) (j ∘ y) (j ∘ z) ∧ ρ ∘ z = ρ ∘ x ∧ z ∘ s = x ∘ s

variable {b : I → MvPolynomial J K} {c : I' → MvPolynomial J' K}
  {j ρ : R →ₐ[K] L} {s : A → J} {t : A' → J'}

theorem Supported.prod (u : Supported b j ρ s) (v : Supported c j ρ t) :
    Supported (product b c) j ρ (Sum.map s t) := by
  refine ⟨Sum.map_injective.mpr ⟨u.inj,v.inj⟩,?_⟩
  intro x y e eq
  rw [product_eval,product_eval] at e
  obtain ⟨z,a,h,i⟩ := u.path (x ∘ Sum.inl) (y ∘ Sum.inl)
    (funext fun k => congrFun e (.inl k)) (funext fun k => congrFun eq (.inl k))
  obtain ⟨w,d,l,r⟩ := v.path (x ∘ Sum.inr) (y ∘ Sum.inr)
    (funext fun k => congrFun e (.inr k)) (funext fun k => congrFun eq (.inr k))
  refine ⟨Sum.elim z w,?_,?_,?_⟩
  · intro m
    rw [product_eval,product_eval]
    exact congrArg₂ Sum.elim (a m) (d m)
  · funext k
    cases k with
    | inl x => exact congrFun h x
    | inr y => exact congrFun l y
  funext k
  cases k with
  | inl x => exact congrFun i x
  | inr y => exact congrFun r y

theorem Collision.projection [Finite J] [Infinite L] [IsDomain R]
    {x y : J → R} (h : Collision b j ρ x y) (u : Supported b j ρ s) :
    AlgebraicIndependent K ((ρ ∘ x) ∘ s) := by
  obtain ⟨z,a,e,d⟩ := u.path x y h.same h.red
  exact h.retains z a e s u.inj d

end Residual

end ThreePlane.Exchange
