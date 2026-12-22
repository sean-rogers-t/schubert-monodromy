module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct

@[expose] public section

/-!
# Support after flat base extension, at a specified point

This direction needs neither finite generation nor faithful flatness:
we are given the prime upstairs. A cyclic vector surviving downstairs
survives upstairs by flat exactness on its annihilator sequence.
-/

noncomputable section
namespace Schubert.Witness
open TensorProduct

variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra R T] [Module.Flat R T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem support_of_flat_baseChange
    {M N : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup N] [Module (T ⊗[R] A) N] [Module T N] [IsScalarTower T (T ⊗[R] A) N]
    [Module A N] [IsScalarTower A (T ⊗[R] A) N]
    (p : PrimeSpectrum A) (q : PrimeSpectrum (T ⊗[R] A))
    (lies : Ideal.comap (Algebra.TensorProduct.includeRight (R:=R) (A:=T) (B:=A)).toRingHom
      q.asIdeal = p.asIdeal)
    (f : M →ₗ[A] N) (e : T ⊗[R] M ≃ₗ[T] N)
    (tmul : ∀ t m, e (t ⊗ₜ[R] m) = t • f m)
    (hp : p ∈ Module.support A M) : q ∈ Module.support (T ⊗[R] A) N := by
  obtain ⟨m,hm⟩ := Module.mem_support_iff'.mp hp
  let v := (LinearMap.toSpanSingleton A M m).restrictScalars R
  have product (t : T) (a : A) : t ⊗ₜ[R] a =
      algebraMap T (T ⊗[R] A) t * algebraMap A (T ⊗[R] A) a := by
    change t ⊗ₜ[R] a = (t ⊗ₜ[R] (1 : A)) * ((1 : T) ⊗ₜ[R] a)
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have calc_smul (u : T ⊗[R] A) : e (v.lTensor T u) = u • f m := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_smul]
    | tmul t a =>
      rw [LinearMap.lTensor_tmul,tmul]
      change t • f (a • m) = _
      rw [map_smul,product,mul_smul,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
  refine Module.mem_support_iff'.mpr ⟨f m,?_⟩
  intro u hu eq
  have zero : v.lTensor T u = 0 := e.injective ((calc_smul u).trans (eq.trans (map_zero _).symm))
  have exactness := Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map v)
  obtain ⟨t,rfl⟩ := (exactness u).mp zero
  apply hu
  clear zero hu eq
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact q.asIdeal.add_mem hx hy
  | tmul t a =>
    rw [LinearMap.lTensor_tmul,product]
    apply q.asIdeal.mul_mem_left
    have mem : (a.val : A) ∈ p.asIdeal := by
      by_contra ha
      exact hm _ ha a.property
    rw [← lies] at mem
    exact mem

end Schubert.Witness
