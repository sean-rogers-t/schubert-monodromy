module

public import Schubert.CycleDegree
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! # The contribution of a rational double point to a zero-cycle -/

noncomputable section
namespace Schubert.Cycles
open CategoryTheory AlgebraicGeometry IsLocalRing DualNumber TrivSqZeroExt

variable {A K : Type*} [CommRing A] [IsLocalRing A] [Field K] [Algebra K A]

private def dualLinearEquiv (k : Type*) [Field k] : k[ε] ≃ₗ[k] k × k where
  toFun t := (t.fst,t.snd)
  invFun t := (t.1,t.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem residue_onto (e : K[ε] ≃ₐ[K] A) :
    Function.Surjective (algebraMap K (ResidueField A)) := by
  intro y
  obtain ⟨a,rfl⟩ := residue_surjective y
  obtain ⟨z,rfl⟩ := e.surjective a
  have zero : residue A (e (inr z.snd)) = 0 := by
    apply mul_self_eq_zero.mp
    rw [← map_mul,← map_mul,inr_mul_inr,map_zero,map_zero]
  refine ⟨z.fst,?_⟩
  have split : z = algebraMap K K[ε] z.fst + inr z.snd := by ext <;> simp <;> rfl
  conv_rhs => rw [split,map_add,map_add,zero,add_zero,e.commutes]
  rfl

theorem length_double (e : K[ε] ≃ₐ[K] A) : Module.length A A = 2 := by
  let u := e.symm.toLinearEquiv.trans (dualLinearEquiv K)
  have : Module.Finite K A := Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective
  have dim : Module.finrank K A = 2 := by
    rw [u.finrank_eq,Module.finrank_prod,Module.finrank_self,one_add_one_eq_two]
  have res : Function.Bijective (algebraMap K (ResidueField A)) :=
    ⟨(algebraMap K (ResidueField A)).injective,residue_onto e⟩
  have size : Module.length K (ResidueField A) = 1 := by
    have : Module.Finite K (ResidueField A) :=
      Module.Finite.of_surjective (Algebra.linearMap K _) res.2
    rw [Module.length_eq_finrank,Module.finrank_of_bijective_algebraMap res,Nat.cast_one]
  have len := length_restrictScalars K A A
  rw [Module.length_eq_of_surjective (R:=ResidueField K) (M:=ResidueField A)
      (residue_surjective (R:=K))] at size
  rw [Module.length_eq_finrank,dim,Nat.cast_ofNat,size,mul_one] at len
  exact len.symm

end Schubert.Cycles
