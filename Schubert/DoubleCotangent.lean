module

public import Schubert.StalkAugment
public import Mathlib.RingTheory.Nakayama

@[expose] public section

/-!
# A cotangent criterion for generators of a polynomial local ring

A nonzero quotient of the cotangent space gives a separating linear
functional, hence a polynomial velocity killing the candidate generators.
Nakayama then promotes generation of the cotangent space to generation
of the maximal ideal.
-/

noncomputable section
namespace Schubert.Double
open Jet MvPolynomial IsLocalRing

variable {K σ : Type*} [Field K] (x : σ → K) (L : MvPolynomial σ K →ₗ[K] K)

/-- The linear remainder of a polynomial is detected without a
choice of coordinates on the cotangent space. -/
theorem remainder (hL : ∀ p ∈ (RingHom.ker (evalK x).toRingHom)^2, L p = 0)
    (p : MvPolynomial σ K) :
    L (p - C (evalK x p)) = evalK x (diff (fun i => L (X i - C (x i))) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalK]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    let w := p - C (evalK x p)
    let v := X i - C (x i)
    have hw : w ∈ RingHom.ker (evalK x).toRingHom := by
      change evalK x w = 0
      simp [w,evalK]
    have hv : v ∈ RingHom.ker (evalK x).toRingHom := by
      change evalK x v = 0
      simp [v,evalK]
    have wz : L (w * v) = 0 := hL _ (by rw [sq]; exact Ideal.mul_mem_mul hw hv)
    have ex : evalK x (X i) = x i := aeval_X _ _
    have eq : p * X i - C (evalK x (p * X i)) = w*v + evalK x p • v + x i • w := by
      rw [map_mul,ex,map_mul,Algebra.smul_def,Algebra.smul_def]
      simp only [algebraMap_eq,v,w]
      ring
    rw [eq,map_add,map_add,wz,zero_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,ex]
    rw [← hp]
    simp only [diff,mkDerivation_X,evalK,aeval_C,Algebra.algebraMap_self_apply]
    rfl

theorem cotangent_span (I : Ideal (MvPolynomial σ K)) (hi : I ≤ RingHom.ker (evalK x).toRingHom)
    (test : ∀ u : σ → K, (∀ p ∈ I, evalK x (diff u p) = 0) → u = 0) :
    RingHom.ker (evalK x).toRingHom ≤ I ⊔ (RingHom.ker (evalK x).toRingHom)^2 := by
  intro p hp
  by_contra bad
  let m := RingHom.ker (evalK x).toRingHom
  have nb : p ∉ (I ⊔ m^2 : Ideal _).restrictScalars K := bad
  obtain ⟨L,ne,sub⟩ := Submodule.exists_le_ker_of_notMem nb
  have hl : ∀ r ∈ (RingHom.ker (evalK x).toRingHom)^2, L r = 0 :=
    fun _ hr => sub (show _ ∈ (I ⊔ m^2 : Ideal _).restrictScalars K from
      (le_sup_right : m^2 ≤ I ⊔ m^2) hr)
  let u := fun i => L (X i - C (x i))
  have zero : u = 0 := by
    apply test
    intro q hq
    rw [← remainder x L hl q]
    apply sub
    apply (le_sup_left : I ≤ I ⊔ m^2)
    have hz : evalK x q = 0 := hi hq
    rwa [hz,map_zero,sub_zero]
  apply ne
  have h := remainder x L hl p
  change evalK x p = 0 at hp
  change L _ = evalK x (diff u p) at h
  have hd : diff (0 : σ → K) = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [diff]
  rwa [hp,map_zero,sub_zero,zero,hd,zero_apply,map_zero] at h


theorem local_generation [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I ≤ RingHom.ker (evalK x).toRingHom)
    (J : Ideal (MvPolynomial σ K)) (hj : J ≤ RingHom.ker (evalK x).toRingHom)
    (test : ∀ u : σ → K, (∀ p ∈ J, evalK x (diff u p) = 0) → u = 0) :
    maximalIdeal (LocalRingAt _ _ hI) ≤ J.map (localMap _ _ hI) := by
  have sub := Ideal.map_mono (f := localMap _ _ hI) (cotangent_span x J hj test)
  rw [Ideal.map_sup,Ideal.map_pow,local_map_ker] at sub
  let A := LocalRingAt _ _ hI
  have fg : (maximalIdeal A).FG := isNoetherian_def.mp inferInstance _
  refine Submodule.le_of_le_smul_of_le_jacobson (R:=A) (M:=A)
    (I:=maximalIdeal A) (N:=J.map (localMap _ _ hI)) fg ?_ ?_
  · rw [← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson (R:=A) ⊥
  rw [sq] at sub
  exact sub

end Schubert.Double
