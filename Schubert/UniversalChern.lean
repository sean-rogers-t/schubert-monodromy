module

public import Schubert.PresentationFinite
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

@[expose] public section

/-!
# The Chern class identity without a presentation assumption

Only the finite list of coefficients through degree k+m is used.
The variables Sᵢ here are the Chern classes of the tautological bundle
itself, so its dual contributes the factor (-1)^i.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


variable {R : Type*} [CommRing R]

structure ChernPair (k m : ℕ) (S Q : ℕ → R) : Prop where
  s0 : S 0 = 1
  q0 : Q 0 = 1
  rank : ∀ i, m < i → Q i = 0
  inverse : ∀ r, 0 < r → r ≤ k+m →
    ∑ i ∈ range (k+1), S i * (if i ≤ r then Q (r-i) else 0) = 0

namespace ChernPair

variable {S Q : ℕ → R} (h : ChernPair k m S Q)

def evaluate (k : ℕ) (S : ℕ → R) : Sym k →+* R :=
  let e := AlgEquiv.ofBijective _ (esymmAlgHom_fin_bijective ℤ k)
  (MvPolynomial.aeval (fun i : Fin k => (-1)^(i.val+1) * S (i.val+1))).toRingHom.comp
    e.symm.toRingEquiv.toRingHom

theorem on_elementary (k : ℕ) (S : ℕ → R) (i : Fin k) :
    evaluate k S (E k (i.val+1)) = (-1)^(i.val+1) * S (i.val+1) := by
  let e := AlgEquiv.ofBijective _ (esymmAlgHom_fin_bijective ℤ k)
  have ee : e (X i) = E k (i.val+1) := by
    change esymmAlgHom (Fin k) ℤ k (X i) = _
    rw [esymmAlgHom,aeval_X]
    rfl
  rw [← ee]
  change aeval (fun j : Fin k => (-1)^(j.val+1) * S (j.val+1)) (e.symm (e (X i))) = _
  rw [AlgEquiv.symm_apply_apply,aeval_X]

include h in
theorem on_complete (r : ℕ) (bound : r ≤ k+m) :
    evaluate k S (H k r) = Q r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases e : r = 0
    · rw [e,show H k 0 = 1 from Subtype.ext (hsymm_zero _ _),map_one,h.q0]
    have hr := Nat.pos_of_ne_zero e
    have eq := h.inverse r hr bound
    rw [sum_range_succ',h.s0,one_mul,ite_eq_left (Nat.zero_le _),Nat.sub_zero,add_comm] at eq
    rw [recursion k hr,map_neg,map_sum,eq_neg_of_add_eq_zero_left eq]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < k := mem_range.mp hi
    have el := on_elementary k S ⟨i,hi'⟩
    change evaluate k S (E k (i+1)) = (-1)^(i+1) * S (i+1) at el
    rw [map_mul,map_mul,map_pow,map_neg,map_one,el,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_mul]
    unfold entries
    split
    · rw [ih _ (by omega) (by omega)]
    · rw [map_zero]

include h in
theorem kills : relations k m ≤ RingHom.ker (evaluate k S) := by
  rw [relations_finite]
  apply Ideal.span_le.mpr
  rintro _ ⟨r,lo,hi,rfl⟩
  exact (h.on_complete r (by omega)).trans (h.rank _ lo)

def hom (h : ChernPair k m S Q) : Gr k m →+* R :=
  Ideal.Quotient.lift (relations k m) (evaluate k S) (fun _ hx => h.kills hx)

theorem sigma_eq (t : ℕ) : h.hom (sigma k m t) = Q t := by
  by_cases ht : m < t
  · rw [sigma_high ht,map_zero,h.rank _ ht]
  exact h.on_complete t (by omega)

end ChernPair

end Schubert.Presentation
