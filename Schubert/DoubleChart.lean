module

public import Schubert.DoubleVertical
public import Schubert.LocalDescent

@[expose] public section

/-!
# A surviving generic divisor gives an infinitesimal double point

The transversality to the source prime kills every residual velocity,
by rigidity of the finite separable function-field extension. A nonzero
vertical velocity also witnesses that the surviving parameter is nonzero
in the local fiber. This uses the actual ideal, not its radical.
-/

noncomputable section
namespace Schubert.Double
open FrameMap Jet GrassIncidence MvPolynomial Augmented Descent IsLocalRing

variable {K k α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] [DecidableEq β] [CharZero K]
  {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem vertical_rigidity (h : Survives k e z) (f : MvPolynomial (SrcIdx α β a) k)
    (hf : ∀ p : MvPolynomial (SrcIdx α β a) k, aeval (entries z) p = 0 ↔ f ∣ p)
    (w : SrcIdx α β a → K)
    (hw : vector (entries z) w (polynomials K α β a) = 0)
    (df : evalK (entries z) (diff w (MvPolynomial.map (algebraMap k K) f)) = 0) :
    w = 0 := by
  obtain ⟨D,hD⟩ := extend_velocity _ _ h.prime f hf df
  have ved : entries (differentiate D z) = w :=
    funext fun i => (entries_diff D z i).trans (hD i)
  rw [← ved,poly_diff,differentiate_forget] at hw
  have dt := (tEquiv (a:=a)).injective (hw.trans (map_zero _).symm)
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  have zero := Derivative.rigid _ alg D (zero_entries _ _ dt)
  exact funext fun i => (hD i).symm.trans (zero _)

variable [DecidableEq α] [DecidableEq (TgtIdx α β a)] {γ : ι → Type*}
    (s : Splittings K α β (fun i => Fintype.card β - a i) γ)

/-- In the centered chart, the local fiber has a nonzero square-zero
generator filling out the entire maximal ideal. -/
theorem chart_double (h : Survives k e z) :
    DoublePoint (A:=sourceLocal s z) ((maximalIdeal (targetLocal s z)).map (pullback s z)) := by
  obtain ⟨f,b,hf,hb,_,⟨⟨r,hr⟩,hr'⟩⟩ := h.index_two
  have fzero : evalK (entries z) (MvPolynomial.map (algebraMap k K) f) = 0 := by
    rw [evalK_map]
    exact (hf f).mpr (dvd_refl _)
  have bzero : evalK (values z) (MvPolynomial.map (algebraMap k K) b) = 0 := by
    rw [evalK_map]
    exact (hb b).mpr (dvd_refl _)
  have non : evalK (entries z) (MvPolynomial.map (algebraMap k K) r) ≠ 0 := by
    rw [evalK_map]
    intro hz
    apply hr'
    rw [hr,show 3=2+1 from rfl,pow_succ]
    exact mul_dvd_mul (dvd_refl _) ((hf _).mp hz)
  have actual := congrArg (MvPolynomial.map (algebraMap k K)) hr
  rw [poly_map,map_mul,map_pow] at actual
  obtain ⟨v,hv,df⟩ := source_direction h f hf
  have vel : vector (entries z) (entries v) (polynomials K α β a) = 0 := by
    rw [poly_diff,hv,map_zero]
  rw [extended_maximal _ _ _ (sourceI_le s z) (targetI_le s z) _ (pullback_apply s z)]
  exact double_of_vertical _ _ _ (sourceI_le s z) (slice_le _ _ _) (poly_base z)
    _ _ _ fzero bzero non actual (entries v) vel df (vertical_rigidity h f hf)

end Schubert.Double
