module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel

/-!
# Invariance of every polynomial factor under a family of shears

Restrict to a line of the family. If a nonzero polynomial is constant
there, each factor is constant whenever the common value is nonzero.
Polynomial interpolation removes the nonvanishing condition.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial

variable {K U : Type} [Field K] {P H : MvPolynomial U K} {x v : U → K}

theorem polynomial_line (P : MvPolynomial U K) (x v : U → K) :
    ∃ p : Polynomial K, ∀ t : K, p.eval t = eval (x+t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun _ => by rw [Polynomial.eval_C,eval_C]⟩
  | add p q p' q' =>
    obtain ⟨f,hf⟩ := p'
    obtain ⟨g,hg⟩ := q'
    exact ⟨f+g,fun t => by rw [Polynomial.eval_add,hf,hg,map_add]⟩
  | mul_X p i p' =>
    obtain ⟨f,hf⟩ := p'
    exact ⟨f*(Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i)),fun t => by
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        hf,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]⟩

variable [Infinite K]

theorem line_continuation (P : MvPolynomial U K) (x y v w : U → K)
    {d : Polynomial K} (hd : d ≠ 0)
    (h : ∀ t : K, d.eval t ≠ 0 → eval (x+t • v) P = eval (y+t • w) P) :
    eval x P = eval y P := by
  obtain ⟨p,hp⟩ := polynomial_line P x v
  obtain ⟨q,hq⟩ := polynomial_line P y w
  have eq : p = q := by
    apply mul_left_cancel₀ hd
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_mul]
    by_cases z : d.eval t = 0
    · rw [z,zero_mul,zero_mul]
    rw [hp,hq,h t z]
  simpa only [zero_smul,add_zero] using ((hp 0).symm.trans
    ((congrArg (Polynomial.eval 0) eq).trans (hq 0)))

theorem factor_constant_on_line (div : H ∣ P) (ne : eval x P ≠ 0)
    (line : ∀ t : K, eval (x+t • v) P = eval x P) (t : K) :
    eval (x+t • v) H = eval x H := by
  obtain ⟨R,rfl⟩ := div
  obtain ⟨p,hp⟩ := polynomial_line H x v
  obtain ⟨q,hq⟩ := polynomial_line R x v
  have eq : p*q = Polynomial.C (eval x (H*R)) := Polynomial.funext fun u => by
    rw [Polynomial.eval_mul,hp,hq,← map_mul,line,Polynomial.eval_C]
  have nz : p*q ≠ 0 := by rw [eq]; exact Polynomial.C_ne_zero.mpr ne
  have deg := Polynomial.natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  rw [eq,Polynomial.natDegree_C] at deg
  have const := Polynomial.eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  have same : p.eval t = p.eval 0 := by rw [const,Polynomial.eval_C,Polynomial.eval_C]
  rw [← hp,same,hp,zero_smul,add_zero]

def LineInvariant (P : MvPolynomial U K) (T : (U → K) →ₗ[K] (U → K)) : Prop :=
  ∀ x (t : K), eval (x+t • T x) P = eval x P

theorem LineInvariant.factor {T : (U → K) →ₗ[K] (U → K)}
    (invariant : LineInvariant P T) (nz : P ≠ 0) (div : H ∣ P) : LineInvariant H T := by
  intro x t
  obtain ⟨y,hy⟩ := not_forall.mp (show ¬∀ y, eval y P = 0 from
    fun h => nz (MvPolynomial.funext fun y => by rw [h,map_zero]))
  let v := y-x
  obtain ⟨d,hd⟩ := polynomial_line P x v
  have ne : d ≠ 0 := by
    intro eq
    have u := hd 1
    rw [eq,Polynomial.eval_zero,one_smul,show x+v = y by unfold v; abel] at u
    exact hy u.symm
  apply line_continuation H _ _ (v+t • T v) v ne
  intro a ha
  have h := factor_constant_on_line div (show eval (x+a • v) P ≠ 0 by rwa [← hd])
    (invariant _) t
  rw [map_add,map_smul,smul_add,smul_comm t a] at h
  rw [smul_add]
  convert h using 2
  abel

end ThreePlane.Exchange.Realize
