module

public import ThreeGlobal.RealizePackFree
public import ThreeGlobal.RealizeOuterChange

/-!
# Reading the two families of flags in the generic combined array
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

namespace Spread

variable {N j : ℕ} {w : Aux n N → L} {r : Raw N → L} {y : ShortValues L ι n N j}
  {z : Address ι n N → L}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem fixed_range (τ : L ≃ₐ[K] L) {A : Mat L n N} (h : ∀ a b, τ (A a b) = A a b) :
    conjugatePlane τ A.mulVecLin.range = A.mulVecLin.range := by
  unfold conjugatePlane
  rw [Matrix.range_mulVecLin,Submodule.map_span,← Set.range_comp]
  congr 1
  exact congrArg Set.range (show (conjugateVec τ).toLinearMap ∘ A.col = A.col from
    funext fun i => funext fun l => h l i)

theorem fixed_planes (τ : L ≃ₐ[K] L) (h : Fixes τ (output r w)) (i) :
    conjugatePlane τ (planes r w i) = planes r w i := by
  have p : conjugatePlane τ (first r w i).mulVecLin.range = (first r w i).mulVecLin.range :=
    fixed_range τ (fun a b => h (.inl (i,b,a)))
  rw [planes]
  split
  · exact p
  next hi =>
    rw [conjugate_sup,p]
    congr 1
    let l : Fin 2 := ⟨i.val-2,by omega⟩
    have e : i = idx l := Fin.ext (by change i.val = 2 + (i.val-2); omega)
    rw [e]
    exact fixed_range τ (fun a b => h (.inr (l,b,a)))

theorem fixed_U (τ : L ≃ₐ[K] L) (h : Fixes τ w) (v) :
    τ ∘ (U w).mulVecLin v = (U w).mulVecLin (τ ∘ v) := by
  funext i
  simp only [Function.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,show τ (U w i k) = U w i k from h _]

theorem pack_planes {g : Frames L ι n N}
    (hf : ∀ i t (ht : t ≤ n+(N+N)), flag (g i) t =
      (columnPrefix (pack r w z y) i ht).mulVecLin.range) :
    inputs g = planes r w := by
  funext i
  rw [inputs,planes]
  split
  · rw [hf _ _ (by omega)]
    congr 2
    ext a b
    exact pack_first i a b
  next hi =>
    rw [hf _ _ (by omega)]
    exact prefix_pair _ (pack_first i) (pack_tail i hi)

theorem pack_front {g : Frames L ι n N}
    (hf : ∀ i t (ht : t ≤ n+(N+N)), flag (g i) t =
      (columnPrefix (pack r w z y) i ht).mulVecLin.range) :
    FrontFlags g j y := by
  intro i t ht
  have le : t ≤ n+(N+N) := by unfold extra at ht; omega
  rw [hf _ _ le,prefix_column,columnFlag,columnFlag]
  apply congrArg (Submodule.span L)
  ext v
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨⟨l.val,lt_of_lt_of_le hl ht⟩,hl,(funext fun a => pack_inner i a _).symm⟩
  rintro ⟨l,hl,rfl⟩
  exact ⟨⟨l.val,lt_of_lt_of_le hl le⟩,hl,funext fun a => pack_inner i a l⟩


end Spread
end ThreePlane.Exchange.Realize
