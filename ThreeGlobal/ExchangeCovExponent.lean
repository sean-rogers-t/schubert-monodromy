module

public import ThreeGlobal.ExchangeCovAction
public import ThreeGlobal.ExchangeCovMatrix

/-!
# Reading the weight from one monomial

Scaling one entry of a vertex frame multiplies each variable by a
power with exponent in {-1,0,1}. The scalar multiplying a nonzero
equation is already determined by any one exponent in its support.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    [CommRing R] [CommRing S] {n : ℕ} {h z : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index h ⊕ T} {p : MvPolynomial J K}

theorem coeff_dilate (p : MvPolynomial J K) (d : J →₀ ℕ) (z : J → K) :
    (aeval (fun j => C (z j) * X j) p).coeff d =
      (d.prod fun j m => z j ^ m) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial g c =>
    have eq : aeval (fun j => C (z j) * X j) (monomial g c) =
        C (g.prod fun j m => z j ^ m) * monomial g c := by
      rw [aeval_monomial,monomial_eq,algebraMap_eq]
      simp only [mul_pow,Finset.prod_mul_distrib,Finsupp.prod,map_prod,map_pow]
      ring
    rw [eq,coeff_C_mul,coeff_monomial]
    split
    · subst d
      rfl
    simp
  | add a b ha hb => simp only [map_add,AddMonoidAlgebra.coeff_add,_root_.add_apply,ha,hb,mul_add]

theorem power_dilate (d : J →₀ ℕ) (w : J → ℤ) {t : K} (ht : t ≠ 0) :
    (d.prod fun j m => (t ^ w j) ^ m) =
      t ^ (∑ j ∈ d.support, w j * (d j : ℤ)) := by
  classical
  unfold Finsupp.prod
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add₀ ht,zpow_mul,zpow_natCast]

variable [DecidableEq (ArmVertex ι n)]

def unitAt (h : ArmVertex ι n → ℕ) (v : ArmVertex ι n) (A : Matrix (Fin (h v)) (Fin (h v)) K) :
    VertexMaps h h K := Pi.mulSingle v A

theorem good_at (v : ArmVertex ι n) {A : Matrix (Fin (h v)) (Fin (h v)) K}
    (nz : A.det ≠ 0) : Good (unitAt h v A) := by
  intro u
  by_cases e : u = v
  · subst u
    simpa [unitAt] using nz
  simp [unitAt,Pi.mulSingle_eq_of_ne e]

def exponent (h : ArmVertex ι n → ℕ) (v : ArmVertex ι n) (i : Fin (h v)) :
    ∀ u, Fin (h u) → ℤ := Pi.single v (Pi.single i 1)

theorem scale_at (v : ArmVertex ι n) (i : Fin (h v)) (t : K) (u : ArmVertex ι n) :
    unitAt h v (MatChar.scale i t) u = Matrix.diagonal fun j => t ^ exponent h v i u j := by
  by_cases e : u = v
  · subst u
    simp only [unitAt,MatChar.scale,Pi.mulSingle_eq_same,exponent,Pi.single_eq_same]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp [unitAt,exponent,Pi.mulSingle_eq_of_ne e,Pi.single_eq_of_ne e]

theorem inv_scale_at (v : ArmVertex ι n) (i : Fin (h v)) {t : K} (ht : t ≠ 0)
    (u : ArmVertex ι n) :
    (unitAt h v (MatChar.scale i t))⁻¹ u =
      Matrix.diagonal fun j => t ^ (-exponent h v i u j) := by
  let A := unitAt h v (MatChar.scale i t)
  have ha : Good A := good_at _ (by rwa [MatChar.scale_det])
  let B := Matrix.diagonal fun j => t ^ (-exponent h v i u j)
  have eq : A u * B = 1 := by
    unfold A B
    rw [scale_at,diagonal_mul_diagonal]
    simp only [← zpow_add₀ ht,add_neg_cancel,zpow_zero,Matrix.diagonal_one]
  have p := congrArg (fun Y => A⁻¹ u * Y) eq
  rw [← Matrix.mul_assoc,show A⁻¹ u * A u = 1 from congrFun ha.left _,Matrix.one_mul,
    Matrix.mul_one] at p
  exact p.symm


def variableWeight (e : J ≃ Block.Index h ⊕ T) (v : ArmVertex ι n) (i : Fin (h v)) : J → ℤ :=
  Sum.elim (fun a : Block.Index h =>
    exponent h v i (armTarget a.1) a.2.1 + -exponent h v i (armSource a.1) a.2.2)
      (fun _ => 0) ∘ e

theorem change_scale (e : J ≃ Block.Index h ⊕ T) (v : ArmVertex ι n) (i : Fin (h v))
    {t : K} (ht : t ≠ 0) (p : MvPolynomial J K) :
    change e (unitAt h v (MatChar.scale i t)) p =
      aeval (fun j => C (t ^ variableWeight e v i j) * X j) p := by
  unfold change
  congr 2
  funext j
  obtain ⟨u,rfl⟩ := e.symm.surjective j
  rcases u with ⟨b,r,c⟩|u
  · simp only [tuple,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl,
      variableWeight,values,move,read,scale_at,inv_scale_at v i ht,
      Matrix.diagonal_map (map_zero C),Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,
      zpow_add₀ ht,map_mul]
    ring
  simp [tuple,variableWeight,other]

theorem char_scale (e : J ≃ Block.Index h ⊕ T) {χ : VertexMaps h h K → K}
    (np : p ≠ 0) (hp : ∀ A, Good A → change e A p = C (χ A) * p)
    (v : ArmVertex ι n) (i : Fin (h v)) :
    ∃ m : ℤ, ∀ t : K, t ≠ 0 → χ (unitAt h v (MatChar.scale i t)) = t ^ m := by
  obtain ⟨d,hd⟩ : ∃ d, p.coeff d ≠ 0 := by
    by_contra! h
    exact np (MvPolynomial.ext _ _ fun k => by rw [h]; rfl)
  refine ⟨∑ j ∈ d.support, variableWeight e v i j * (d j : ℤ),fun t ht => ?_⟩
  have eq := hp _ (good_at v (show (MatChar.scale i t).det ≠ 0 by rwa [MatChar.scale_det]))
  rw [change_scale _ _ _ ht] at eq
  have a := congrArg (fun P : MvPolynomial J K => P.coeff d) eq
  rw [coeff_dilate,power_dilate d _ ht,coeff_C_mul] at a
  exact mul_right_cancel₀ hd a.symm

end ThreePlane.Exchange.Branch.FrameLaw
