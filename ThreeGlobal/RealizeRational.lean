module

public import ThreeGlobal.RealizeSeparation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.NumDen

/-!
# Reduced rational functions fixed by shears

If a reduced rational function is invariant under a shear family, then
both members of its reduced fraction are invariant individually. This
allows the separation argument to include zeros as well as poles.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module MvPolynomial

variable {K U ι κ : Type} [Field K] {d : ℕ}

theorem polynomial_linear [Fintype U] (T : (U → K) →ₗ[K] (U → K))
    (P : MvPolynomial U K) : ∃ Q, ∀ x, eval x Q = eval (T x) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a,fun _ => by rw [eval_C,eval_C]⟩
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun x => by rw [map_add,hp,hq,map_add]⟩
  | mul_X a i ha =>
    obtain ⟨p,hp⟩ := ha
    let q := ∑ j, X j * C (T (Pi.single j 1) i)
    have ev (x : U → K) : eval x q = T x i := by
      have hx : ∑ j, x j • Pi.single j (1 : K) = x := by
        simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using
          (show ∑ j, Pi.single j (x j) = x from Finset.univ_sum_single x)
      unfold q
      conv_rhs => rw [← hx]
      rw [map_sum,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul,map_mul,eval_X,eval_C,Pi.smul_apply,smul_eq_mul]
    exact ⟨p*q,fun x => by rw [map_mul,hp,ev,map_mul,eval_X]⟩

variable [Infinite K] [Fintype U] {P Q : MvPolynomial U K}

def RationalLine (P Q : MvPolynomial U K) (T : (U → K) →ₗ[K] (U → K)) : Prop :=
  ∀ x (t : K), eval (x+t • T x) P * eval x Q = eval (x+t • T x) Q * eval x P

omit [Infinite K] [Fintype U] in
theorem RationalLine.symm {T : (U → K) →ₗ[K] (U → K)} (h : RationalLine P Q T) :
    RationalLine Q P T := fun x t => (h x t).symm

theorem RationalLine.zeros {T : (U → K) →ₗ[K] (U → K)} (h : RationalLine P Q T)
    (cop : IsRelPrime P Q) (x : U → K) (t : K) (zero : eval x P = 0) :
    eval (x+t • T x) P = 0 := by
  let D : (U → K) →ₗ[K] (U → K) := LinearMap.id + t • T
  obtain ⟨R,hR⟩ := polynomial_linear D P
  obtain ⟨S,hS⟩ := polynomial_linear D Q
  have cross : R * Q = S * P := MvPolynomial.funext fun u => by
    rw [map_mul,map_mul,hR,hS]
    exact h u t
  obtain ⟨B,hB⟩ := cop.dvd_of_dvd_mul_right (show P ∣ R*Q by rw [cross]; exact dvd_mul_left _ _)
  change eval (D x) P = 0
  rw [← hR,hB,map_mul,zero,zero_mul]

variable [IsAlgClosed K]

theorem RationalLine.numerator {T : (U → K) →ₗ[K] (U → K)}
    (h : RationalLine P Q T) (cop : IsRelPrime P Q) (nil : ∀ x, T (T x) = 0) :
    LineInvariant P T := by
  intro x t
  by_cases zero : eval x P = 0
  · exact (h.zeros cop x t zero).trans zero.symm
  obtain ⟨p,hp⟩ := polynomial_line P x (T x)
  have deg : p.degree = 0 := by
    by_contra ne
    obtain ⟨u,root⟩ := IsAlgClosed.exists_root p ne
    have v := h.zeros cop _ (-u) ((hp u).symm.trans root)
    rw [map_add,map_smul,nil,smul_zero,add_zero,neg_smul,add_neg_cancel_right] at v
    exact zero v
  have eq : p.eval t = p.eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero deg.le,Polynomial.eval_C,Polynomial.eval_C]
  rw [← hp,eq,hp,zero_smul,add_zero]

variable [DecidableEq ι] [Fintype ι] [Fintype κ]

/-- Exact preservation of the rational function after clearing denominators. -/
def RationalInterval (A S : ι → Submodule K (Vector K d))
    (P Q : MvPolynomial (Entry ι κ d) K) : Prop :=
  ∀ (i : ι) (v : Vector K d) (φ : Vector K d →ₗ[K] K),
    φ v = 0 → (S i ≤ φ.ker ∨ v ∈ A i) → RationalLine P Q (shear κ i v φ)

theorem RationalInterval.product {A S : ι → Submodule K (Vector K d)}
    {R T : MvPolynomial (Entry ι κ d) K} (h : RationalInterval A S R T)
    (cop : IsRelPrime R T) : IntervalInvariant A S (R*T) := by
  intro i v φ zero allow x t
  have r := h i v φ zero allow
  have nil := shear_nil (κ := κ) i v φ zero
  rw [map_mul,map_mul,r.numerator cop nil,r.symm.numerator cop.symm nil]

end ThreePlane.Exchange.Realize
