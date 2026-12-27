module

public import ThreeGlobal.ExchangeWeightCoefficient

/-!
# Vanishing of the character on a marked subobject

In a free pointed chart over a generic family, projective agreement
along the pure extensions forces a nonzero coefficient of the mixed
prime to survive at the split family. The character then has weight
zero on the marked dimension.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Covariant.weight_zero_of_extension
    {e : J ≃ Block.Index d ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
    (h : Covariant L e p σ) (hp : Prime p) (mix : ∃ j, e.symm (.inr j) ∈ p.vars)
    (a : Chart K d r) {x : a.Slot → L} {M : Family d L} {I : Subspaces d L}
    (hx : AlgebraicIndependent K x) (hi : AlgebraicIndependent K (values M))
    (hm : a.outer x = M) (ha : ∀ v, (a.gauge v).plane (a.gr x v) = I v)
    (agree : ∀ W, Window I I W → ∀ i j,
      (plug K e (values M) p).coeff i * (plug K e (values (M+W)) p).coeff j =
      (plug K e (values (M+W)) p).coeff i * (plug K e (values M) p).coeff j) :
    characterWeight σ (ranks I) = 0 := by
  subst M
  obtain ⟨U,proj,free⟩ := a.prescribe_kept hx ha
  have keep : keeps (a.outer x) I := by
    intro b t ht
    rw [← ha,← a.incl_range] at ht ⊢
    obtain ⟨u,rfl⟩ := ht
    refine ⟨a.family x true b *ᵥ u,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,a.incl_move]
  have hz := plug_ne_zero_extension hp mix hi proj free (Y := 0)
    (fun _ => ⟨0,map_zero _⟩) 0
  rw [zero_smul,add_zero] at hz
  obtain ⟨i,hi'⟩ := MvPolynomial.exists_coeff_ne_zero hz
  have same := coefficient_extension hp mix hi proj free agree hi' (-(a.outer x))
  have split : a.outer x + Projection.first U (-(a.outer x)) =
      Projection.split U (a.outer x) := by
    have last : Projection.last U (a.outer x) = 0 := by
      funext b
      apply Matrix.mulVec_injective
      funext t
      rw [Pi.zero_apply,Matrix.zero_mulVec]
      exact (proj.last_window keep).2 b t
    rw [Projection.split,last,sub_zero,sub_eq_add_neg]
    funext b
    rw [Pi.add_apply,Pi.add_apply,Pi.neg_apply,Projection.first,Projection.first,
      Pi.neg_apply,Matrix.mul_neg,Matrix.neg_mul]
  rw [split] at same
  refine h.weight_zero (M := Projection.split U (a.outer x)) ?_ U proj proj.commutes
  intro z
  exact hi' (by rw [← same,z]; rfl)

end ThreePlane.Exchange.Obstruction
