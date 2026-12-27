module

public import ThreeGlobal.ExchangeCovCharacter

/-!
# Specializing the character at arbitrary extension points

Write the two intertwined families as Wₑ Uₛ and Uₜ Wₑ. This clears
matrix inverses without an adjugate. Multiply both sides by the same
product of determinants, with enough powers to remove negative
exponents and to vanish on the complement of the frame group.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    [CommRing R] [CommRing S] {n : ℕ} {h z : ArmVertex ι n → ℕ}

variable [Fintype ι]

def detPart (σ : VectorZ ι n) (U : VertexMaps h h R) : R :=
  ∏ v, (U v).det ^ ((σ v).toNat + 1)

theorem detPart_map (i : R →+* S) (σ : VectorZ ι n) (U : VertexMaps h h R) :
    i (detPart σ U) = detPart σ (fun v => (U v).map i) := by
  unfold detPart
  rw [map_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [map_pow,i.map_det]; rfl

theorem detPart_zero {U : VertexMaps h h L} (hu : ¬ Good U) (σ : VectorZ ι n) :
    detPart σ U = 0 := by
  unfold Good at hu
  push Not at hu
  obtain ⟨v,hv⟩ := hu
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hv,zero_pow (Nat.succ_ne_zero _)])

theorem Good.detPart_ne {U : VertexMaps h h L} (hu : Good U) (σ : VectorZ ι n) :
    detPart σ U ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hu v)

theorem Good.denominator {U : VertexMaps h h L} (hu : Good U) (σ : VectorZ ι n) :
    detPart (-σ) U * factor σ U = detPart σ U := by
  unfold detPart factor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Pi.neg_apply,← zpow_natCast,← zpow_add₀ (hu v),← zpow_natCast]
  congr 1
  omega

def left (U : VertexMaps h h R) (W : Family h R) : Family h R :=
  fun a => U (armTarget a) * W a

def right (U : VertexMaps h h R) (W : Family h R) : Family h R :=
  fun a => W a * U (armSource a)

def identityValue [Algebra K R] (e : J ≃ Block.Index h ⊕ T) (p : MvPolynomial J K)
    (σ : VectorZ ι n) (U : VertexMaps h h R) (W : Family h R) (y : T → R) : R :=
  detPart (-σ) U * aeval (tuple e (left U W) y) p -
    detPart σ U * aeval (tuple e (right U W) y) p

variable {e : J ≃ Block.Index h ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}

theorem identityValue_zero
    (law : ∀ U : VertexMaps h h K, Good U → change e U p = C (factor σ U) * p)
    (U : VertexMaps h h K) (W : Family h K) (y : T → K) :
    identityValue e p σ U W y = 0 := by
  unfold identityValue
  by_cases hu : Good U
  · have eq : move U U⁻¹ (right U W) = left U W := by
      funext a
      rw [move,right,left,Matrix.mul_assoc _ _ ((U⁻¹) _),Matrix.mul_assoc,
        show U (armSource a) * U⁻¹ (armSource a) = 1 from congrFun hu.right _,Matrix.mul_one]
    rw [aeval_eq_eval,aeval_eq_eval,← eq,← eval_change,law _ hu,map_mul,eval_C,
      ← mul_assoc,hu.denominator,sub_self]
  rw [detPart_zero hu,detPart_zero hu,zero_mul,zero_mul,sub_self]

theorem identityValue_map [Algebra K R] [Algebra K S]
    (e : J ≃ Block.Index h ⊕ T) (p : MvPolynomial J K) (σ : VectorZ ι n)
    (i : R →ₐ[K] S) (U : VertexMaps h h R) (W : Family h R) (y : T → R) :
    i (identityValue e p σ U W y) = identityValue e p σ
      (fun v => (U v).map i.toRingHom) (fun a => (W a).map i.toRingHom) (i ∘ y) := by
  have eq (M : Family h R) : (fun j => i (tuple e M y j)) =
      tuple e (fun a => (M a).map i.toRingHom) (i ∘ y) := by
    funext j
    simp only [tuple,Function.comp_apply]
    cases e j <;> rfl
  have det (w : VectorZ ι n) :
      i (detPart w U) = detPart w (fun v => (U v).map i.toRingHom) :=
    detPart_map i.toRingHom _ _
  simp only [identityValue,map_sub,map_mul,det,comp_aeval_apply,eq,left,right,Matrix.map_mul]

  rfl

abbrev Rows (h : ArmVertex ι n → ℕ) :=
  Σ v, Fin (h v) × Fin (h v)

theorem extend_zero [Infinite K]
    (law : ∀ U : VertexMaps h h K, Good U → change e U p = C (factor σ U) * p)
    (U : VertexMaps h h L) (W : Family h L) (y : T → L) :
    identityValue e p σ U W y = 0 := by
  let S := Rows h ⊕ Block.Index h ⊕ T
  let A : VertexMaps h h (MvPolynomial S K) :=
    fun v => Matrix.of fun i j => X (.inl ⟨v,i,j⟩)
  let B : Family h (MvPolynomial S K) :=
    fun a => Matrix.of fun i j => X (.inr (.inl ⟨a,i,j⟩))
  let c : T → MvPolynomial S K := fun w => X (.inr (.inr w))
  have ident : identityValue e p σ A B c = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero,← aeval_eq_eval,identityValue_map,identityValue_zero law]
  let x : S → L := Sum.elim (fun u => U u.1 u.2.1 u.2.2) (Sum.elim (values W) y)
  have ea : (fun v => (A v).map (aeval (R := K) x).toRingHom) = U :=
    funext fun _ => Matrix.ext fun _ _ => aeval_X (R := K) x _
  have eb : (fun a => (B a).map (aeval (R := K) x).toRingHom) = W :=
    funext fun _ => Matrix.ext fun _ _ => aeval_X (R := K) x _
  have ec : aeval (R := K) x ∘ c = y := funext fun _ => aeval_X (R := K) x _
  have z := congrArg (aeval (R := K) x) ident
  rwa [identityValue_map,ea,eb,ec,map_zero] at z

theorem covariant_of_law [Infinite K]
    (law : ∀ U : VertexMaps h h K, Good U → change e U p = C (factor σ U) * p) :
    Covariant L e p σ := by
  let _ : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  intro M N U hu f
  have hU : Good U := hu
  let W : Family h L := fun a => M a * U⁻¹ (armSource a)
  have l : left U W = N := by
    funext a
    unfold left W
    rw [← Matrix.mul_assoc,f a,Matrix.mul_assoc,
      show U (armSource a) * U⁻¹ (armSource a) = 1 from congrFun hU.right _,Matrix.mul_one]
  have r : right U W = M := by
    funext a
    unfold right W
    rw [Matrix.mul_assoc,show U⁻¹ (armSource a) * U (armSource a) = 1 from
      congrFun hU.left _,Matrix.mul_one]
  apply MvPolynomial.funext
  intro y
  rw [map_mul,eval_C,eval_plug,eval_plug]
  apply mul_left_cancel₀ (hU.detPart_ne (-σ))
  rw [← mul_assoc]
  have z := extend_zero law U W y
  rw [identityValue,l,r,sub_eq_zero,← hU.denominator σ] at z
  exact z

end ThreePlane.Exchange.Branch.FrameLaw
