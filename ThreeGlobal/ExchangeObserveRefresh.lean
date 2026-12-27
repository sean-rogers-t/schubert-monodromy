module

public import ThreeGlobal.ExchangeObserveRigid

/-!
# Polynomial continuation when the retained coordinates agree

A comparison between a generic tuple and every companion tuple over
that field gives the cleared identity everywhere. No genericity at the
target pair is required.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open MvPolynomial

variable {K L S E : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  {x : S → L}

open Classical in
private def companion (D : Set S) (u v : S → E) (i : S) : E :=
  if i ∈ D then v i else u i

open Classical in
private def copied (D : Set S) : MvPolynomial S K →+* MvPolynomial S (MvPolynomial S K) :=
  eval₂Hom (C.comp C) (fun i => if i ∈ D then X i else C (X i))

private theorem copied_eval (D : Set S) (P : MvPolynomial S K) (u v : S → E) :
    eval v (map (aeval u).toRingHom (copied D P)) = aeval (companion D u v) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show copied D (C c) = C (C c) from eval₂Hom_C _ _ _,map_C,eval_C,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,aeval_C]
  | add P Q f g => rw [map_add,map_add,map_add,f,g,map_add]
  | mul_X P i f =>
    rw [map_mul,map_mul,map_mul,f,map_mul,aeval_X]
    rw [show copied D (X (R := K) i) = if i ∈ D then X i else C (X i)
      from eval₂Hom_X' _ _ _]
    by_cases h : i ∈ D <;> simp [h,companion]

theorem compare_companions [Infinite L] (free : AlgebraicIndependent K x)
    (D : Set S) (P Q : MvPolynomial S K)
    (h : ∀ y : S → L, (∀ i ∉ D, x i = y i) →
      aeval x P * aeval y Q = aeval y P * aeval x Q)
    {u v : S → E} (same : ∀ i ∉ D, u i = v i) :
    aeval u P * aeval v Q = aeval v P * aeval u Q := by
  classical
  have eq : C P * copied D Q = copied D P * C Q := by
    apply map_injective (aeval x).toRingHom (algebraicIndependent_iff_injective_aeval.mp free)
    apply MvPolynomial.funext
    intro y
    simp only [map_mul,map_C,eval_C,copied_eval]
    exact h _ (fun i hi => by simp [companion,hi])
  have ac : companion D u v = v := by
    funext i
    by_cases h : i ∈ D
    · simp [companion,h]
    simp [companion,h,same i h]
  have spec := congrArg (eval v) (congrArg (map (aeval u).toRingHom) eq)
  simp only [map_mul,map_C,eval_C,copied_eval,ac] at spec
  exact spec

end ThreePlane.Exchange.CutField
