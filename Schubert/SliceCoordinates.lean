module

public import Schubert.LinearSlice
public import Schubert.Pullback

@[expose] public section

noncomputable section
namespace Schubert.FrameMap
open MvPolynomial

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] {a : ι → ℕ}

theorem poly_base (z : SFrame K α β a) (i : TgtIdx α β a) :
    Jet.evalK (entries z) (polynomials K α β a i) = values z i :=
  congrFun (eval_polynomials (k := K) z) i

/-- The polynomial velocity of the target agrees with the differential on frames. -/
theorem poly_diff (z v : SFrame K α β a) :
    Jet.vector (entries z) (entries v) (polynomials K α β a) =
      tEquiv (a := a) (differential z v) := by
  let A := (Jet.evalK (entries z)).toRingHom
  let D := Jet.diff (entries v)
  have base : (fun i => A (X i)) = sEquiv (a := a) z := funext fun i => aeval_X _ _
  have vel : (fun i => A (D (X i))) = sEquiv (a := a) v := by
    funext i
    change Jet.evalK (entries z) (Jet.diff (entries v) (X i)) = entries v i
    simp [Jet.evalK, Jet.diff]
  have h := map_polynomial_diff (a := a) A X (fun i => D (X i))
  rw [base, vel, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  have der := derivative_polynomial (a := a) D X
  funext i
  exact (congrArg A (congrFun der i)).trans (congrFun h i)

/-- Pullback along the frame map commutes with extension of the coefficient field. -/
theorem poly_map (b : MvPolynomial (TgtIdx α β a) k) :
    MvPolynomial.map (algebraMap k K) (aeval (polynomials k α β a) b) =
      aeval (polynomials K α β a) (MvPolynomial.map (algebraMap k K) b) := by
  have sub : MvPolynomial.map (algebraMap k K) ∘ polynomials k α β a =
      polynomials K α β a := by
    have h := map_polynomial (a := a) (α := α) (β := β) (MvPolynomial.map (algebraMap k K)) X
    simp only [MvPolynomial.map_X] at h
    exact h
  have h := map_eval₂ (algebraMap k K) (polynomials k α β a) b
  rw [sub] at h
  exact h

theorem target_diff (D : Derivation k K K) (z : SFrame K α β a) :
    tEquiv (a := a) (differentiateTarget D (forget z)) = fun i => D (values z i) := by
  funext i
  rcases i with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

end Schubert.FrameMap
