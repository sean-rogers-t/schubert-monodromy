module

public import ThreeGlobal.ExchangeGaugeFixed

/-!
# Coefficient agreement from independent motions of the first point

The partner block may be correlated with the first. Separate
independence of the first pointed chart and the partner suffices
once discarded velocities can be lifted with the partner fixed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Block.Chart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Matrix CutField MvPolynomial
open scoped Classical

variable {K L J T ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {d : ArmVertex ι n → ℕ}
    {a : Chart K d r} {x : a.Slot → L} {N : Family d L} {w : Bool}
    {e : J ≃ Index d ⊕ T} {p : MvPolynomial J K} {δ : Derivation K L L}

def Freeze (a : Chart K d r) (w : Bool) (x : a.Slot → L) (N : Family d L) : Prop :=
  ∀ i ∈ a.discard w, ∃ δ : Derivation K L L,
    (∀ j, δ (x j) = (Pi.single i 1 : a.Slot → L) j) ∧ ∀ b, (N b).map δ = 0

variable [Fintype ι]

theorem zero_outer (h : ∀ j, δ (x j) = 0) (b : ArmArrow ι n) :
    (a.outer x b).map δ = 0 := by
  ext i j
  change δ (values (a.outer x) ⟨b,i,j⟩) = 0
  rw [← a.eval_outer x,Function.comp_apply,chain_for_entries]
  simp only [h,mul_zero,Finset.sum_const_zero]

theorem change_outer {i : a.Slot} {W : Family d L}
    (h : ∀ j, δ (x j) = (Pi.single i 1 : a.Slot → L) j)
    (rate : ∀ k, values W k = aeval x (pderiv i (a.polynomials k)))
    (b : ArmArrow ι n) : (a.outer x b).map δ = W b := by
  ext u v
  change δ (values (a.outer x) ⟨b,u,v⟩) = values W ⟨b,u,v⟩
  rw [← a.eval_outer x,Function.comp_apply,rate_single δ h,rate]

theorem Freeze.agrees [CharZero K] (f : a.Freeze w x N)
    (hx : AlgebraicIndependent K x) (hn : AlgebraicIndependent K (values N))
    (np : p ≠ 0) (minor : Minors (plug K e (values (a.outer x)) p) (plug K e (values N) p)) :
    a.Agrees e w p := by
  intro E _ _ u v same i j
  rw [coeff_outer,coeff_outer,coeff_outer,coeff_outer]
  apply universal_cross _ same
  intro k hk
  obtain ⟨δ,h,fixed⟩ := f k hk
  have z : ∀ t, δ (values N t) = 0 := by
    rintro ⟨b,s,t⟩
    exact congrArg (fun A => A s t) (fixed b)
  have eq := minor.rate (nonzero_plug e hn np) δ (fixed_coeff e δ z p) i j
  apply (algebraicIndependent_iff_injective_aeval.mp hx)
  rw [map_mul,map_mul,← rate_single δ h,← rate_single δ h]
  rwa [coeff_outer,coeff_outer] at eq

end ThreePlane.Exchange.Block.Chart
