module

public import ThreeGlobal.ExchangeUniBatch
public import ThreeGlobal.ExchangeCompressed
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Reading further tests from algebraic witnesses

The coordinates given by a witness for a compiled conjunction satisfy
the original formula after dropping the extra variable. The same point
can be used for an arbitrary finite family of additional tests.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

open QF QF.Compact QF.DNF

variable {σ α E : Type} [Field E]

omit [DecidableEq T] in
theorem equations_point (x : T → E) (z : Option σ → E) (b : Block T σ)
    (h : ∀ t ∈ equations b, Term.eval x z t = 0) :
    Good x (z ∘ some) b := by
  have lift (a : Term T σ) :
      Term.eval x z (liftVar a) = Term.eval x (z ∘ some) a := by
    induction a <;> simp [liftVar,Term.eval, *]
  obtain ⟨l,ls⟩ := b
  by_cases he : ls = []
  · subst ls
    simpa [equations,Good,lift] using h
  simp only [equations,List.isEmpty_iff,he,↓reduceIte,List.forall_mem_cons,
    List.forall_mem_map,Term.eval_sub,Term.eval_one,sub_eq_zero,Term.eval_mul,
    Term.eval_var,eval_product,lift] at h
  refine ⟨h.2,(tests_ne _ _ _).mp ?_⟩
  intro g
  have hz := h.1
  simp [g] at hz

def equationsOf (f : QF T σ) : List (Term T (Option σ)) :=
  equations ((parse f).getD ([],[]))

variable [DecidableEq α] [Fintype α] [Encodable α]

def inspect {f : QF T σ} (w : Yes (equationsOf f)) (p : α → QF T σ) : α → Bool :=
  answers (w.2.1 ∘ some) p w.1

theorem inspect_algebra [IsAlgClosed E] [Algebra (Base T) E]
    {f : QF T σ} (hf : Recognized f) {w : Yes (equationsOf f)}
    (ok : checkYes (equationsOf f) w = true) (p : α → QF T σ) :
    ∃ y : σ → E, Holds (algebraMap (Base T) E ∘ params) y f ∧
      ∀ i, (inspect (f := f) w p i = true ↔
        Holds (algebraMap (Base T) E ∘ params) y (p i)) := by
  obtain ⟨z,hz,r⟩ := answers_realized E (w.2.1 ∘ some) p w.1
    (Bool.and_eq_true_iff.mp ok).1
  refine ⟨point w.2.1 z ∘ some,?_,r⟩
  obtain ⟨b,hb⟩ := hf
  apply (parse_iff _ _ hb).mp
  apply equations_point
  intro t ht
  exact at_witness ok hz _ (by rwa [equationsOf,hb,Option.getD_some])

theorem inspect_point [IsAlgClosed E] (x : T → E) (hx : AlgebraicIndependent ℤ x)
    {f : QF T σ} (hf : Recognized f) {w : Yes (equationsOf f)}
    (ok : checkYes (equationsOf f) w = true) (p : α → QF T σ) :
    ∃ y : σ → E, Holds x y f ∧
      ∀ i, (inspect (f := f) w p i = true ↔ Holds x y (p i)) := by
  let j : Base T →+* E := IsFractionRing.lift
    (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hx
  let : Algebra (Base T) E := j.toAlgebra
  have e : algebraMap (Base T) E ∘ params = x := by
    funext i
    change j (algebraMap (MvPolynomial T ℤ) (Base T) (MvPolynomial.X i)) = x i
    exact (IsFractionRing.lift_algebraMap (K := Base T)
      (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hx _).trans (MvPolynomial.aeval_X x i)
  have r := inspect_algebra (E := E) hf ok p
  rwa [e] at r

end ThreePlane.Compute.Code
