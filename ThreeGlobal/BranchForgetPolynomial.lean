module

public import ThreeGlobal.BranchForgetBase

/-!
# Specialization after adjoining independent variables
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open MvPolynomial ThreePlane.Cover ThreePlane.Pair
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L Ω A E F I J : Type} [Field K] [Field L] [Field Ω] [CommRing A]
    [Field E] [Field F] [Algebra K L] [Algebra K Ω] [Algebra K A]

theorem gauss_generic [Algebra F L] (j : A →ₐ[K] L) (hj : Function.Injective j)
    (ha : ∀ a, IsAlgebraic F (j a))
    {e : J → L} (he : AlgebraicIndependent (algebraicClosure F L) e) :
    ∃ f : MvPolynomial J A →ₐ[K] L, Function.Injective f ∧
      (∀ a, f (C a) = j a) ∧ ∀ i, f (X i) = e i := by
  let T := algebraicClosure F L
  let u : A →+* T := j.toRingHom.codRestrict T (fun a => mem_algebraicClosure_iff.mpr (ha a))
  have hu : Function.Injective u := fun _ _ h => hj (congrArg Subtype.val h)
  let v := (aeval (R := T) e).toRingHom.comp (MvPolynomial.map u)
  have hv (a) : v (C a) = j a := by
    rw [show v (C a) = aeval e (MvPolynomial.map u (C a)) from rfl,map_C,aeval_C]
    rfl
  let f : MvPolynomial J A →ₐ[K] L :=
    {toRingHom := v, commutes' := fun c => (hv _).trans (j.commutes c)}
  refine ⟨f,(fun _ _ eq => MvPolynomial.map_injective u hu (he eq)),hv,?_⟩
  intro i
  change aeval e (MvPolynomial.map u (X i)) = e i
  rw [map_X, aeval_X]

theorem gauss_special (ρ : A →ₐ[K] Ω) [Algebra K E] [Algebra Ω E] [IsScalarTower K Ω E]
    {e : J → E} (he : AlgebraicIndependent Ω e) :
    ∃ w : MvPolynomial J A →ₐ[K] E,
      (∀ a, w (C a) = algebraMap Ω E (ρ a)) ∧ (∀ i, w (X i) = e i) ∧
      ∀ q i, q.coeff i = 1 → w q ≠ 0 := by
  let v := (aeval (R := Ω) e).toRingHom.comp (MvPolynomial.map ρ.toRingHom)
  have hv (a) : v (C a) = algebraMap Ω E (ρ a) := by
    change aeval e (MvPolynomial.map ρ.toRingHom (C a)) = _
    rw [map_C,aeval_C]
    rfl
  let w : MvPolynomial J A →ₐ[K] E :=
    {toRingHom := v, commutes' := fun c => by
      change v (C (algebraMap K A c)) = _
      rw [hv,ρ.commutes,← IsScalarTower.algebraMap_apply]}
  refine ⟨w,hv,?_,?_⟩
  · intro i
    change aeval e (MvPolynomial.map ρ.toRingHom (X i)) = e i
    rw [map_X,aeval_X]
  intro q i hi hz
  have eq : MvPolynomial.map ρ.toRingHom q = 0 := he (hz.trans (map_zero _).symm)
  have h := MvPolynomial.ext_iff.mp eq i
  rw [coeff_map, hi, map_one, AddMonoidAlgebra.coeff_zero] at h
  exact one_ne_zero h

theorem gauss_lift [Algebra K E] [Algebra Ω E] (j : A →ₐ[K] L) (ρ : A →ₐ[K] Ω)
    (f : MvPolynomial J A →ₐ[K] L) (w : MvPolynomial J A →ₐ[K] E)
    (σ : L ≃ₐ[K] L)
    (lift : ∀ z, ∃ y, j y = σ (j z) ∧ ρ y = ρ z)
    (fc : ∀ a, f (C a) = j a) (wc : ∀ a, w (C a) = algebraMap Ω E (ρ a))
    (fe : ∀ i, σ (f (X i)) = f (X i)) :
    ∀ p, ∃ q, f q = σ (f p) ∧ w q = w p := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b,hb,eb⟩ := lift a
    exact ⟨C b,by rw [fc,hb,fc],by rw [wc,eb,wc]⟩
  | add p q hp hq =>
    obtain ⟨u,hu,eu⟩ := hp
    obtain ⟨v,hv,ev⟩ := hq
    exact ⟨u+v,by rw [map_add,map_add,map_add,hu,hv],by rw [map_add,map_add,eu,ev]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu,eu⟩ := hp
    exact ⟨u*X i,by rw [map_mul,map_mul,map_mul,hu,fe],by rw [map_mul,map_mul,eu]⟩

theorem new_variables (K Ω J : Type) [Field K] [Field Ω] [Algebra K Ω] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra Ω E)
      (_ : IsScalarTower K Ω E) (e : J → E), AlgebraicIndependent Ω e := by
  let R := MvPolynomial J Ω
  let E := FractionRing R
  let i := IsScalarTower.toAlgHom Ω R E
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,i ∘ X,
    (algebraicIndependent_X J Ω).map (f := i) (IsFractionRing.injective R E).injOn⟩

end Branch

end ThreePlane.Exchange
