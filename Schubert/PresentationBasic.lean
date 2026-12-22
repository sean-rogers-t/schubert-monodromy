module

public import Schubert.AlternantBasic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Integral symmetric-polynomial presentation for the Grassmannian

The variables are the roots of the dual tautological subbundle. The
Chern classes of the quotient are complete homogeneous functions.
The ideal uses all vanishing Chern classes above rank m.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


abbrev Sym (k : ℕ) := ↥(symmetricSubalgebra (Fin k) ℤ)

def H (k t : ℕ) : Sym k := ⟨hsymm _ _ t,hsymm_isSymmetric _ _ _⟩

def relations (k m : ℕ) : Ideal (Sym k) :=
  Ideal.span {p | ∃ t : ℕ, m < t ∧ p = H k t}

/-- The integral Schubert presentation. -/
abbrev Gr (k m : ℕ) := Sym k ⧸ relations k m

abbrev mk (k m : ℕ) := Ideal.Quotient.mk (relations k m)

def sigma (k m t : ℕ) : Gr k m := mk k m (H k t)

theorem sigma_high {t : ℕ} (h : m < t) : sigma k m t = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨t,h,rfl⟩)

theorem sigma_zero : sigma k m 0 = 1 := by
  have h : H k 0 = 1 := Subtype.ext (hsymm_zero _ _)
  rw [sigma,h,map_one]

def rect (k m : ℕ) := weight (fun _ : Fin k => m)

def entries (k r d : ℕ) : Sym k := if d ≤ r then H k (r-d) else 0

def schur (b : Fin k → ℕ) : Sym k :=
  Matrix.det (Matrix.of fun (i j : Fin k) => entries k (b j) (k-1-i.val))

def point (k m : ℕ) : Gr k m := mk k m (schur (rect k m))

def raw (k m : ℕ) : Sym k →+ ℤ where
  toFun p := integral m p.val
  map_zero' := by simp [integral]
  map_add' p q := by simp [integral,mul_add]

theorem descend {f : Sym k →+ ℤ}
    (vanish : ∀ t : ℕ, m < t → ∀ p : Sym k, f (H k t * p) = 0) :
    (relations k m).toAddSubgroup ≤ f.ker := by
  intro x hx
  change f x = 0
  have hx' : x ∈ Submodule.span (Sym k) {p : Sym k | ∃ t : ℕ, m < t ∧ p = H k t} := hx
  suffices ∀ p : Sym k, f (x * p) = 0 by simpa using this 1
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t,ht,rfl⟩ := h
    exact vanish t ht
  | zero => simp
  | add x y _ _ a b => intro p; rw [add_mul,map_add,a p,b p,add_zero]
  | smul a x _ h =>
    intro p
    rw [smul_eq_mul,mul_comm a x,mul_assoc]
    exact h _

def degreeAux (f : Sym k →+ ℤ)
    (vanish : ∀ t : ℕ, m < t → ∀ p : Sym k, f (H k t * p) = 0) :
    Gr k m →+ ℤ :=
  QuotientAddGroup.lift (relations k m).toAddSubgroup f (descend vanish)

theorem degreeAux_mk (f : Sym k →+ ℤ)
    (vanish : ∀ t : ℕ, m < t → ∀ p : Sym k, f (H k t * p) = 0)
    (p : Sym k) : degreeAux f vanish (mk k m p) = f p := rfl

end Schubert.Presentation
