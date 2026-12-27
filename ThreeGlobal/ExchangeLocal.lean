module

public import ThreeGlobal.ExchangeLocalSupport
public import ThreeGlobal.ExchangeIndependent

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι]
  {ar : ι → Arrows n L} {H : Packet ι n L}

/-- Every stabilizer action on the balanced cuts inside a packet
can be realized while fixing all balanced cuts in its quotient. -/
theorem supported_cuts (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar H) (σ : L ≃ₐ[K] L)
    (ha : ∀ t, σ (entries ar t) = entries ar t)
    (hσ : ∀ v, conjugatePlane σ (H v) = H v) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (entries ar t) = entries ar t) ∧
      (∀ v, conjugatePlane τ (H v) = H v) ∧
      (∀ I : Packet ι n L, preserved ar I → I ≤ H → euler (rk I) (rk H - rk I) = 0 →
        ∀ v, conjugatePlane τ (I v) = conjugatePlane σ (I v)) ∧
      (∀ J : Packet ι n L, preserved ar J → H ≤ J → euler (rk J - rk H) (dims ι n - rk J) = 0 →
        ∀ v, conjugatePlane τ (J v) = J v) := by
  refine supported_cuts_of ?_ hi h σ ha hσ
  intro A B _ _ x y hind s hs
  exact independent_action hind s hs

end ThreePlane.Exchange
