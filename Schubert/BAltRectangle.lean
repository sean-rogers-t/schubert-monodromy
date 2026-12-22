module

public import Schubert.BAltDifferential
public import Schubert.PresentationBasic

@[expose] public section

/-! # The differential at the descending rectangle weight -/

noncomputable section
namespace Schubert.BAlt
open MvPolynomial Alternant Finset

variable {k : ℕ}

private theorem rename_swap {i j : Fin k} (ne : i ≠ j) :
    rename (Equiv.swap i j) (delta k) = -delta k := by
  let M : Matrix (Fin k) (Fin k) (Pol k) :=
    Matrix.of fun r c => X r ^ weight (0 : Fin k → ℕ) c
  let σ := Equiv.swap i j
  have e : (rename (R:=ℤ) σ).mapMatrix M = M.submatrix σ id := by
    ext r c
    simp [M,AlgHom.mapMatrix_apply]
  change rename σ M.det = -M.det
  rw [AlgHom.map_det,e,Matrix.det_permute,show σ = _ from rfl,Equiv.Perm.sign_swap ne]
  simp

private theorem tie_zero (f : Pol k) (sym : IsSymmetric f)
    (d : Fin k →₀ ℕ) {i j : Fin k} (ne : i ≠ j) (tie : d i = d j) :
    (delta k * f).coeff d = 0 := by
  let σ := Equiv.swap i j
  have eq : d.mapDomain σ = d := by
    apply Finsupp.ext
    intro r
    obtain ⟨l,rfl⟩ := σ.surjective r
    rw [Finsupp.mapDomain_apply_of_injective σ.injective]
    unfold σ
    by_cases hl : l = i
    · subst l
      rwa [Equiv.swap_apply_left]
    by_cases hr : l = j
    · subst l
      rw [Equiv.swap_apply_right,tie]
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  have h := coeff_rename_mapDomain σ σ.injective (delta k * f) d
  rw [eq,map_mul,sym σ,rename_swap ne,neg_mul] at h
  have neg : -(delta k * f).coeff d = (delta k * f).coeff d := by simpa using h
  omega

/-- Lowering a nonfinal exponent creates a tie with its successor.
Only the final variable contributes, with multiplier m minus one. -/
theorem coeff_rectangle (m : ℕ) (f : Pol k) (sym : IsSymmetric f) :
    (D (delta k * f)).coeff (exp (Presentation.rect k m)) =
      ((m : ℤ)-1) * (hsymm (Fin k) ℤ 1 * (delta k * f)).coeff
        (exp (Presentation.rect k m)) := by
  rw [coeff_D,coeff_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases last : i.val + 1 = k
  · have h : exp (Presentation.rect k m) i = m := by
      simp only [exp_apply,Presentation.rect,weight]
      omega
    rw [h]
  let j : Fin k := ⟨i.val + 1, by omega⟩
  have ne : i ≠ j := by
    intro h
    have e : i.val = i.val + 1 := congrArg Fin.val h
    omega
  let d := exp (Presentation.rect k m) - Finsupp.single i 1
  have tie : d i = d j := by
    simp only [d,Finsupp.tsub_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne ne.symm,exp_apply,Presentation.rect,weight]
    change m + (k-1-i.val) - 1 = m + (k-1-(i.val+1)) - 0
    omega
  rw [coeff_X_mul',tie_zero f sym d ne tie,ite_self,mul_zero,mul_zero]

end Schubert.BAlt
