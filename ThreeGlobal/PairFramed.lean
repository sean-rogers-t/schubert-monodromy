module

public import ThreeGlobal.PairMatch

/-!
# Natural equivalence of pointed framed lifts with chain lifts

The reference planes in the geometric fiber can be obtained, for
example, by evaluating the two projections from the ordered-pair stalk.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Affine Schubert.Descent

variable {A B K L ι : Type} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra K A]
    [Algebra K B] [Algebra K L] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L} {H P : Submodule L (Fin n → L)}
    (s : Shape a n m)
    (e : ExactPlane a m (cellOver L x) H) (e' : ExactPlane a m (cellOver L x) P)
    {u₀ : PlaneLifts a m x H P (AlgHom.id K L)}
    {Z : Bases ι n L} {z : ChainPair (heights s) k L} (h : Matches u₀ Z z)
    [IsLocalRing A] [IsLocalRing B]

def framedChains (w : A →ₐ[K] L) [IsLocalHom w] :
    PlaneLifts a m x H P w × BasisLifts Z w ≃ ChainLifts z w where
  toFun b := (matches_lift s e e' h b.1 b.2).choose
  invFun t := ((matches_preimage s e e' h t).choose,
    (matches_preimage s e e' h t).choose_spec.choose)
  left_inv := by
    rintro ⟨u,Y⟩
    have h₁ := (matches_lift s e e' h u Y).choose_spec
    have h₂ := (matches_preimage s e e' h (matches_lift s e e' h u Y).choose).choose_spec.choose_spec
    obtain ⟨h₃,h₄⟩ := h₂.coordinates h₁
    exact Prod.ext h₃ (Subtype.ext h₄)
  right_inv t := by
    obtain hh := (matches_preimage s e e' h t).choose_spec.choose_spec
    exact Subtype.ext (matches_unique s e e' _ _ (matches_lift s e e' h _ _).choose_spec hh)

include e e' h in
theorem framedChains_natural {w : A →ₐ[K] L} {w' : B →ₐ[K] L} [IsLocalHom w] [IsLocalHom w']
    (u : PlaneLifts a m x H P w) (b : BasisLifts Z w)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    framedChains s e e' h w' (u.map f hf,b.map f hf) =
      (framedChains s e e' h w (u,b)).map f hf :=
  Subtype.ext (matches_unique s e e' _ _ (matches_lift s e e' h _ _).choose_spec
    ((matches_lift s e e' h u b).choose_spec.map f hf))

end ThreePlane.Pair
