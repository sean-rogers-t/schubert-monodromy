module

public import Schubert.SliceIdeal
public import Schubert.Ramification

@[expose] public section

/-! # The two divisor equations on centered Grassmannian charts

First restrict the frame equation with its exact multiplicity. We test
the surviving linear terms in the quotients by the chart equations and
test the square by a second jet, allowing arbitrary local denominators.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence MvPolynomial Augmented Module

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype α] [Fintype β]
  [Fintype ι] {γ : ι → Type*} {a : ι → ℕ}
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) {z : SFrame K α β a}
  [DecidableEq (TgtIdx α β a)] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  [CharZero K] {e : (ι × β) ≃ Out α β ι a}

def SimpleAt {σ : Type*} (x : σ → K) (I : Ideal (MvPolynomial σ K))
    (f : MvPolynomial σ K) : Prop :=
  evalK x f = 0 ∧ ∀ t, evalK x t ≠ 0 → t * f ∉ I ⊔ (RingHom.ker (evalK x).toRingHom)^2

theorem sliced_order (h : Survives k e z) (norm : Normalized s (forget z)) :
    ∃ (f : Src K α β a) (b : Tgt K α β a) (u : Src K α β a),
      SimpleAt (entries z) (sourceI s z) f ∧ SimpleAt (values z) (targetI s z) b ∧
      evalK (entries z) u ≠ 0 ∧ aeval (polynomials K α β a) b = f^2*u ∧
      (∀ r t, evalK (entries z) r ≠ 0 → r * (f^2*u) - f^3*t ∉ sourceI s z) ∧
      (∀ r, evalK (entries z) r ≠ 0 → r * (f^2*u) ∉ sourceI s z ⊔
        (RingHom.ker (evalK (entries z)).toRingHom)^3) := by
  obtain ⟨f,b,hf,hb,_,⟨⟨u,hu⟩,hu'⟩⟩ := h.index_two
  have fzero : evalK (entries z) (MvPolynomial.map (algebraMap k K) f) = 0 := by
    rw [evalK_map]
    exact (hf f).mpr (dvd_refl _)
  have bzero : evalK (values z) (MvPolynomial.map (algebraMap k K) b) = 0 := by
    rw [evalK_map]
    exact (hb b).mpr (dvd_refl _)
  have non : evalK (entries z) (MvPolynomial.map (algebraMap k K) u) ≠ 0 := by
    rw [evalK_map]
    intro hz
    apply hu'
    rw [hu,show 3=2+1 from rfl,pow_succ]
    exact mul_dvd_mul (dvd_refl _) ((hf _).mp hz)
  have actual := congrArg (MvPolynomial.map (algebraMap k K)) hu
  rw [poly_map,map_mul,map_pow] at actual
  obtain ⟨v,hv,df⟩ := source_direction h f hf
  have tang : P (a:=a) s (forget z)
      (vector (entries z) (entries v) (polynomials K α β a)) = 0 := by
    rw [poly_diff,hv,map_zero,map_zero]
  obtain ⟨fst,cube⟩ := slice_order (entries z) (P (a:=a) s (forget z))
    (polynomials K α β a) (values z) (poly_base z) (slice_onto s z norm)
    _ _ fzero non (entries v) tang df
  have third := slice_cube (entries z) (P (a:=a) s (forget z))
    (polynomials K α β a) (values z) (poly_base z) (slice_onto s z norm)
    _ _ fzero non (entries v) tang df
  refine ⟨_,_,_,⟨fzero,fst⟩,⟨bzero,?_⟩,non,actual,cube,third⟩
  obtain ⟨w,hw,db⟩ := target_direction s h norm b hb
  have veq : vector (values z) w X = w := by
    funext i
    simp [vector,evalK,diff]
  apply Jet.first (evalK (values z)) (diff w)
    (constraints (P (a:=a) s (forget z)) X (values z)) _
    (eval_constraints_of_base _ _ _ _ (base_X z)) _ bzero db
  intro i
  rw [diff_constraints,veq,hw,Pi.zero_apply]

end Schubert.Descent
