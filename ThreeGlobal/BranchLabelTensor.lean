module

public import ThreeGlobal.BranchLabelDivisor

public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A common reduction of two embeddings over a valuation ring
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

namespace Residual
open TensorProduct

variable {K V A B E : Type} [Field K] [CommRing V] [CommRing A] [CommRing B] [Field E]
    [IsDomain V] [IsDomain A] [IsDomain B]


section

variable [Algebra V A] [Algebra V B]

omit [IsDomain V] [IsDomain B] in
private theorem left_regular [Module.Flat V B] {a : A} (ne : a ≠ 0) :
    IsSMulRegular (A ⊗[V] B) a :=
  Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr ne)

omit [IsDomain V] [IsDomain B] in
private theorem left_nz [Module.Flat V B] {a : A} (ne : a ≠ 0)
    (x : A ⊗[V] B) (eq : (a ⊗ₜ[V] (1 : B)) * x = 0) : x = 0 := by
  apply left_regular (V := V) (B := B) ne
  change a • x = a • (0 : A ⊗[V] B)
  rw [smul_zero]
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  exact eq

omit [IsDomain V] [IsDomain A] in
private theorem right_nz [Module.Flat V A] {b : B} (ne : b ≠ 0)
    (x : A ⊗[V] B) (eq : ((1 : A) ⊗ₜ[V] b) * x = 0) : x = 0 := by
  let c := Algebra.TensorProduct.comm V A B
  apply c.injective
  rw [map_zero]
  apply left_nz ne
  simpa only [c,map_mul,map_zero,Algebra.TensorProduct.comm_tmul] using congrArg c eq

private theorem flat_val [ValuationRing V] (inj : Function.Injective (algebraMap V A)) :
    Module.Flat V A := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot,Module.isTorsionFree_iff_algebraMap_injective]
  exact inj

end

theorem common [Algebra V A] [Algebra V B] [Algebra V E] [ValuationRing V]
    (i : Function.Injective (algebraMap V A)) (k : Function.Injective (algebraMap V B))
    (r : A →ₐ[V] E) (s : B →ₐ[V] E) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra V D)
      (f : A →ₐ[V] D) (g : B →ₐ[V] D) (p : D →ₐ[V] E),
      Function.Injective f ∧ Function.Injective g ∧ (∀ a, p (f a) = r a) ∧
        (∀ b, p (g b) = s b) := by
  let u := Algebra.TensorProduct.productMap r s
  have : u.ker.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,m,le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ u.ker)
  have : P.IsPrime := m.1.1
  let v := Ideal.Quotient.mkₐ V P
  let f := v.comp (Algebra.TensorProduct.includeLeft : A →ₐ[V] A ⊗[V] B)
  let g := v.comp (Algebra.TensorProduct.includeRight : B →ₐ[V] A ⊗[V] B)
  let p := Ideal.Quotient.liftₐ P u (fun _ h => le h)
  have : Module.Flat V A := flat_val i
  have : Module.Flat V B := flat_val k
  refine ⟨_,inferInstance,inferInstance,inferInstance,f,g,p,?_,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra ne
    have e : a ⊗ₜ[V] (1 : B) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp ha
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes e m
    exact mem_nonZeroDivisors_iff.mpr
      ⟨left_nz ne,fun x h => left_nz ne x ((mul_comm _ _).trans h)⟩
  · apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    by_contra ne
    have e : (1 : A) ⊗ₜ[V] b ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hb
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes e m
    exact mem_nonZeroDivisors_iff.mpr
      ⟨right_nz ne,fun x h => right_nz ne x ((mul_comm _ _).trans h)⟩
  · intro a
    change r a * s 1 = _
    rw [map_one,mul_one]
  intro b
  change r 1 * s b = _
  rw [map_one,one_mul]

variable [Algebra K V] [Algebra K A] [Algebra K B] [Algebra K E]

/-- No assumption on the relative dimension, on finiteness of extension,
or on linear disjointness of the factors. -/
theorem amalgamate [ValuationRing V]
    (i : V →ₐ[K] A) (k : V →ₐ[K] B)
    (hi : Function.Injective i) (hk : Function.Injective k)
    (r : A →ₐ[K] E) (s : B →ₐ[K] E) (eq : ∀ v, r (i v) = s (k v)) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra K D)
      (f : A →ₐ[K] D) (g : B →ₐ[K] D) (p : D →ₐ[K] E),
      Function.Injective f ∧ Function.Injective g ∧ (∀ a, p (f a) = r a) ∧
        (∀ b, p (g b) = s b) ∧ (∀ v, f (i v) = g (k v)) := by
  let : Algebra V A := i.toRingHom.toAlgebra
  let : Algebra V B := k.toRingHom.toAlgebra
  let : Algebra V E := (r.comp i).toRingHom.toAlgebra
  have : IsScalarTower K V A := IsScalarTower.of_algebraMap_eq fun z => (i.commutes z).symm
  have : IsScalarTower K V B := IsScalarTower.of_algebraMap_eq fun z => (k.commutes z).symm
  have : IsScalarTower K V E := IsScalarTower.of_algebraMap_eq fun z => ((r.comp i).commutes z).symm
  let u : A →ₐ[V] E := { toRingHom := r.toRingHom, commutes' := fun _ => rfl }
  let w : B →ₐ[V] E := { toRingHom := s.toRingHom, commutes' := fun v => (eq v).symm }
  obtain ⟨D,_,_,_,f,g,p,x,y,a,b⟩ := common (V := V) (A := A) (B := B) hi hk u w
  let : Algebra K D := Algebra.compHom D (algebraMap K V)
  have : IsScalarTower K V D := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨D,inferInstance,inferInstance,inferInstance,f.restrictScalars K,
    g.restrictScalars K,p.restrictScalars K,x,y,a,b,fun v =>
    (f.commutes v).trans (g.commutes v).symm⟩

end Residual

end ThreePlane.Exchange
