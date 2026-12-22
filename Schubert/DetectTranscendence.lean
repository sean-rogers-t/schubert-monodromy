module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Schubert.Extend
public import Schubert.BranchPrime

@[expose] public section

/-! # Detecting algebraicity by vertical derivations -/

noncomputable section
namespace Schubert.Derivative
open IntermediateField Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]

theorem detect_transcendence (x : E) (hx : Transcendental K x) :
    ∃ D : Derivation K E E, D x = 1 := by
  let L := IntermediateField.adjoin K {x}
  let t : L := AdjoinSimple.gen K x
  let u : K[X] →ₐ[K] L := aeval t
  have eval (p : K[X]) : (u p : E) = aeval x p :=
    DFunLike.congr_fun (show (L.val.comp u) = aeval x by ext; simp [u,t,L]) p
  have frac (z : L) : ∃ p q : K[X], u q ≠ 0 ∧ z * u q = u p := by
    obtain ⟨p,q,hq⟩ := (mem_adjoin_simple_iff K z.val).mp z.property
    rw [← eval,← eval] at hq
    have eq : z = u p / u q := Subtype.ext hq
    by_cases h : u q = 0
    · rw [h,div_zero] at eq
      exact ⟨0,1,by simp,by simp [eq]⟩
    exact ⟨p,q,h,(eq_div_iff h).mp eq⟩
  let F := u.toLinearMap.comp (derivative : K[X] →ₗ[K] K[X])
  have mul (p q : K[X]) : F (p * q) = u p * F q + u q * F p := by
    change u (derivative (p * q)) = u p * u (derivative q) + u q * u (derivative p)
    rw [derivative_mul,map_add,map_mul,map_mul,add_comm,mul_comm (u (derivative p))]
  have base (r : K) : F (algebraMap K K[X] r) = 0 := by
    change u (derivative (C r)) = 0
    rw [derivative_C,map_zero]
  have ker (p : K[X]) (h : u p = 0) : F p = 0 := by
    have hp := (transcendental_iff.mp hx p) (by rw [← eval,h]; rfl)
    rw [hp,map_zero]
  obtain ⟨D,hD⟩ := extend_to_field u F mul base ker frac
  have one : D t = 1 := by
    have a := hD X
    change D (aeval t X) = u (derivative X) at a
    rwa [aeval_X,derivative_X,map_one] at a
  have : CharZero L := ⟨fun m n h => by
    simpa using congrArg L.val h⟩
  obtain ⟨d,hd⟩ := extend (E:=E) D
  exact ⟨d,(hd t).trans (by rw [one,map_one])⟩

theorem algebraic_of_rigid (K : Type*) [Field K] [Algebra K E]
    (rigidity : ∀ D : Derivation K E E, ∀ x, D x = 0) : Algebra.IsAlgebraic K E := by
  constructor
  intro x
  by_contra h
  obtain ⟨D,hD⟩ := detect_transcendence x h
  exact one_ne_zero (hD.symm.trans (rigidity D x))

end Schubert.Derivative
