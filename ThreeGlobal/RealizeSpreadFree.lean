module

public import ThreeGlobal.RealizeSpreadVelocity
import Mathlib.Tactic.FinCases

/-!
# Algebraic independence of all the raw rectangular columns
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open Matrix ThreePlane.Frame ThreePlane.Profile

namespace Spread

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n N d t : ℕ}

theorem deriv_mul (δ : Derivation K L L) (A : Mat L n N) (B : Mat L N d) :
    (A * B).map δ = A.map δ * B + A * B.map δ := by
  ext r j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem output_free [CharZero K] {x : Raw N → L} {w : Aux n N → L}
    (hi : AlgebraicIndependent K (Sum.elim x w)) : AlgebraicIndependent K (output x w) := by
  have hx : AlgebraicIndependent K x := hi.comp Sum.inl Sum.inl_injective
  have hw : AlgebraicIndependent K w := hi.comp Sum.inr Sum.inr_injective
  apply Four.Data.independent_iff.mpr
  intro f
  let A : Fin 4 → Mat L (n+(N+N)) N := fun i => Matrix.of fun r j => f (.inl (i,j,r))
  let b : Fin 2 → Mat L (n+(N+N)) n := fun i => Matrix.of fun r j => f (.inr (i,j,r))
  let B : Fin 4 → Mat L (n+(N+N)) n := ![0,0,b 0,b 1]
  obtain ⟨v,t,h₁,h₂⟩ := velocity hx hw A B
  obtain ⟨δ,h⟩ := Four.Data.independent_iff.mp hi (Sum.elim v t)
  have hU : (U w).map δ = U t := by ext a c; exact h (.inr (.inl (a,Fin.natAdd n c)))
  have hZ : (Z w).map δ = Z t := by ext a c; exact h (.inr (.inl (a,Fin.castAdd (N+N) c)))
  have hP (i) : (P x i).map δ = P v i := by ext a c; exact h (.inl (i,Fin.castAdd N c,a))
  have hR (i) : (R w i).map δ = R t i := by ext a c; exact h (.inr (.inr (.inl (i,a,c))))
  have hD (i) : (D w i).map δ = D t i := by ext a c; exact h (.inr (.inr (.inr (.inl (i,a,c)))))
  have hS (i) : (S w i).map δ = S t i := by ext a c; exact h (.inr (.inr (.inr (.inr (i,a,c)))))
  have first_eq (i) : (first x w i).map δ = A i := by
    rw [first,← h₁ i]
    split <;> simp only [Matrix.map_add _ (map_add δ),deriv_mul,hU,hP,hZ,hR]
  have tail_eq (i) : (tail x w (idx i)).map δ = b i := by
    have e : B (idx i) = b i := by fin_cases i <;> rfl
    rw [tail,Matrix.map_add _ (map_add δ),deriv_mul,deriv_mul,first_eq,hD,hZ,hS,← e]
    exact h₂ i
  refine ⟨δ,?_⟩
  rintro (⟨i,j,r⟩|⟨i,j,r⟩)
  · exact congrArg (fun Y => Y r j) (first_eq i)
  exact congrArg (fun Y => Y r j) (tail_eq i)

end Spread
end ThreePlane.Exchange.Realize
