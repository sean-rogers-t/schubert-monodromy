module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensoring two domains over algebraically closed constants

Specialize one factor at a closed point preserving a nonzero coordinate
of each of two tensors. Only finitely many coefficients are needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Independent

open TensorProduct Module

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- A nonzero function on a finite type domain survives at some K-point. -/
theorem specialize_nonzero (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra K B] [IsDomain B] [Algebra.FiniteType K B] {b : B} (hb : b ≠ 0) :
    ∃ φ : B →ₐ[K] K, φ b ≠ 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have hn : b ∉ (⊥ : Ideal B).jacobson := by
    rw [← Ideal.radical_eq_jacobson, Ideal.IsPrime.radical (by infer_instance), Ideal.mem_bot]
    exact hb
  rw [Ideal.jacobson,Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨m,⟨_,hm⟩,hbm⟩ := hn
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let f : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ K m),fun e => hbm ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (f.injective (e.trans (map_zero f).symm))

private theorem survives_specialization [IsAlgClosed K] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType K B] {x y : A ⊗[K] B} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  classical
  let e := Free.chooseBasis K A
  let c : A ⊗[K] B ≃ₗ[K] _ := equivFinsuppOfBasisLeft e
  obtain ⟨i,hi⟩ : ∃ i, c x i ≠ 0 := by
    by_contra! h
    exact hx (c.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨j,hj⟩ : ∃ j, c y j ≠ 0 := by
    by_contra! h
    exact hy (c.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨φ,hφ⟩ := specialize_nonzero K (mul_ne_zero hi hj)
  let f : A ⊗[K] B →ₐ[K] A := Algebra.TensorProduct.lift (AlgHom.id K A)
    ((Algebra.ofId K A).comp φ) (fun _ _ => Commute.all _ _)
  have coord (z : A ⊗[K] B) (k) : e.repr (f z) k = φ (c z k) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show f (a ⊗ₜ[K] b) = (φ b) • a by
        simp [f,Algebra.smul_def,mul_comm],map_smul,smul_apply]
      rw [show c (a ⊗ₜ[K] b) k = e.repr a k • b from
        equivFinsuppOfBasisLeft_apply_tmul_apply e a b k,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    | add a b ha hb => simp only [map_add,add_apply,ha,hb]
  intro hxy
  apply hφ
  rw [map_mul,← coord,← coord]
  have hm : f x * f y = 0 := by rw [← map_mul,hxy,map_zero]
  rcases mul_eq_zero.mp hm with h|h <;> simp [h]

private theorem enlarge {S T : Subalgebra K B} (h : S ≤ T) {x : A ⊗[K] B}
    (hx : x ∈ S.baseChange A) : x ∈ T.baseChange A := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion h) z,?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

/-- This form is sufficient for the injectivity argument over the jointly
independent coordinates, without any finite generation of either field. -/
theorem noZeroDivisors [IsAlgClosed K] [IsDomain A] [IsDomain B] :
    NoZeroDivisors (A ⊗[K] B) := by
  constructor
  intro x y h
  obtain ⟨S,hS,xS⟩ := exists_fg_and_mem_baseChange x
  obtain ⟨T,hT,yT⟩ := exists_fg_and_mem_baseChange y
  let U := S ⊔ T
  have : Algebra.FiniteType K U := (Subalgebra.fg_iff_finiteType U).mp (hS.sup hT)
  let f := Algebra.TensorProduct.map (AlgHom.id A A) U.val
  have inj : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap U.val.toLinearMap Subtype.val_injective
  obtain ⟨z,rfl⟩ := enlarge (T := U) le_sup_left xS
  obtain ⟨w,rfl⟩ := enlarge (T := U) le_sup_right yT
  change f z * f w = 0 at h
  change f z = 0 ∨ f w = 0
  rw [← map_mul] at h
  by_contra! e
  exact survives_specialization (fun hz => e.1 (by rw [hz,map_zero]))
    (fun hw => e.2 (by rw [hw,map_zero])) (inj (h.trans (map_zero f).symm))

end ThreePlane.Exchange.Independent
