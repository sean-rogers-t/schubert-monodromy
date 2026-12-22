module

public import Schubert.FoldVertical

@[expose] public section

/-! # The divisor field is algebraic over the target when the obstruction survives -/

noncomputable section
namespace Schubert.Fold
open Matrix Augmented FrameMap Derivative MvPolynomial

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] {a : ι → ℕ}

theorem kill_coordinates {σ : Type*} {x : σ → K} (prime : GenericDivisor k x)
    (D : Derivation k K K) (vanish : ∀ i, D (x i) = 0) (t : K) : D t = 0 := by
  have kill (p : MvPolynomial σ k) : D (aeval x p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C,D.map_algebraMap]
    | add p q hp hq => rw [map_add,map_add,hp,hq,zero_add]
    | mul_X p i hp =>
      rw [map_mul,aeval_X,D.leibniz,hp,vanish,smul_zero,smul_zero,zero_add]
  obtain ⟨p,q,hq,eq⟩ := prime.generates t
  have he := congrArg D eq
  rw [D.leibniz,kill,kill,smul_zero,zero_add,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hq

variable [Fintype ι] [DecidableEq ι] [DecidableEq β] [CharZero K]
    {z : SFrame K α β a} (e : (ι × β) ≃ Out α β ι a)

theorem no_vertical (det : (M e z).det = 0)
    (cert : ∃ b, test e z b ≠ 0)
    (D : Derivation k K K) (h : differential z (differentiate D z) = 0) :
    differentiate D z = 0 := by
  obtain ⟨b,hb⟩ := cert
  let w := differentiate D z
  let T := (differentiate D w).1
  obtain ⟨hx,hv,hc,hb'⟩ := vertical h
  have hr : M e z *ᵥ pack e T = (2 : K) • second e z.2.2.1 (pack e w.1) := by
    rw [eq_iff]
    intro i r
    simp only [second,LinearEquiv.symm_apply_apply]
    exact congrFun (second_vertical D h i) r
  have he : M e z *ᵥ ((2 : K)⁻¹ • pack e T) = second e z.2.2.1 (pack e w.1) := by
    rw [mulVec_smul,hr,inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]
  have hz := obstruction (M e z) _ (quad e z.2.2.1) b det hb (pack e w.1) _
    ((ker_iff e z _).mpr hx) he
  have t : (differentiate D z).1 = 0 := (pack e).injective (hz.trans (map_zero _).symm)
  refine Prod.ext t (Prod.ext (funext fun i => ?_) (Prod.ext hc (funext fun i => ?_)))
  · rw [hv,t]; simp
  · rw [hb',t]; simp

theorem algebraic (prime : GenericDivisor k (entries z))
    (det : (M e z).det = 0) (hc : ∃ b, test e z b ≠ 0) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (values z))) K := by
  let L := IntermediateField.adjoin k (Set.range (values z))
  apply algebraic_of_rigid
  intro D
  have vanish (i : TgtIdx α β a) : D (values z i) = 0 :=
    D.map_algebraMap (⟨_,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩ : L)
  let d := D.restrictScalars k
  have zero : differentiateTarget d (forget z) = 0 := by
    apply (tEquiv (a := a)).injective
    rw [map_zero]
    funext i
    rcases i with ⟨i,r⟩ | ⟨i,t⟩ | ⟨i,t,j⟩ | ⟨i,r,j⟩
    · exact vanish (.inl (i,r))
    · exact vanish (.inr (.inl (i,t)))
    · exact vanish (.inr (.inr (.inl ⟨i,t,j⟩)))
    · exact vanish (.inr (.inr (.inr ⟨i,r,j⟩)))
  have hz := no_vertical e det hc d ((differentiate_forget d z).trans zero)
  apply kill_coordinates prime d
  intro i
  rw [← entries_diff,hz,map_zero,Pi.zero_apply]

end Schubert.Fold
