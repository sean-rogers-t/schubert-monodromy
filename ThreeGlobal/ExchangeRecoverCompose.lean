module

public import ThreeGlobal.ExchangeRecoverClassify
public import ThreeGlobal.ExchangeRecoverPairData

/-!
# Concatenating full towers and comparing raw pair data
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Realize

variable {G H A B Ω Ψ Φ Θ : Type} [Group G] [Group H] [Group A] [Group B]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {α : A →* Perm Φ} {β : B →* Perm Θ}
  {xs ys : List (ℕ × ℕ)}

/-- The inner list comes first in the reading order. -/
theorem Tower.append (inner : Tower α xs) (outer : Tower π ys) :
    Tower (wreath π α) (xs ++ ys) := by
  induction inner with
  | @point _ _ _ a one =>
    obtain ⟨_,h⟩ := wreath_point (α := a) π one
    exact outer.transfer h.symm
  | @layer J U Q I Λ _ _ _ _ a q j d xs prev lo hi stage ih =>
    have image := (wrap_iff.mpr stage).same
    have : Finite (Ω × I) := ih.full.finite
    let := Fintype.ofFinite (Ω × I)
    have t := Tower.layer ih lo hi (wrap_iff.mp (wreath_wrap _ (subsetAction Λ j)))
    exact t.transfer ((wreath_assoc π q _).trans (wreath_right π image.symm))

theorem PairData.product {f : Ω ≃ Ψ} {e : Φ ≃ Θ} (base : PairData π ρ f)
    (inner : PairData α β e) (moves : ∀ x y, ∃ g, α g x = y)
    (moves' : ∀ x y, ∃ h, β h x = y) :
    PairData (wreath π α) (wreath ρ β) (f.prodCongr e) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨l,d⟩
  rw [wreath_orbit moves,wreath_orbit moves']
  simp only [prodCongr_apply,Prod.map,base i j k l,inner a b c d,f.injective.eq_iff]

theorem PairData.full_product {f : Ω ≃ Ψ} {e : Φ ≃ Θ} (base : PairData π ρ f)
    (inner : PairData α β e) (left : Full α) (right : Full β) :
    PairData (wreath π α) (wreath ρ β) (f.prodCongr e) :=
  base.product inner left.transitive right.transitive

end ThreePlane.Exchange.Wreath
