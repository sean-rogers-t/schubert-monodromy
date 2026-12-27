module

public import ThreeGlobal.ExchangeOrientationRatios

/-!
# From a tested tangent to projective dependence

The derivative treats the opposite entries as indeterminates, even
when they depend on the chart. Both orientations use the same argument.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open Branch MvPolynomial ThreePlane.Cover

variable {K L S T I J : Type} [Field K] [Field L] [Algebra K L]
  {a : S → L} {y : T → L} {x : I → L}

variable (i : S)

theorem change_C (p : MvPolynomial S K) :
    change i (C p : MvPolynomial T _) = C (pderiv i p) := by
  classical
  ext1 d
  rw [coeff_change,coeff_C,coeff_C]
  split <;> simp

theorem change_add (p q : MvPolynomial T (MvPolynomial S K)) :
    change i (p+q) = change i p + change i q := by
  ext1 d
  rw [coeff_change,AddMonoidAlgebra.coeff_add,add_apply,map_add,
    AddMonoidAlgebra.coeff_add,add_apply,coeff_change,coeff_change]

theorem change_X (p : MvPolynomial T (MvPolynomial S K)) (j : T) :
    change i (p * X j) = change i p * X j := by
  classical
  ext1 d
  rw [coeff_change,coeff_mul_X',coeff_mul_X',coeff_change]
  split <;> simp

theorem change_mul_C (p : MvPolynomial T (MvPolynomial S K)) (q : MvPolynomial S K) :
    change i (p * C q) = change i p * C q + p * C (pderiv i q) := by
  ext1 d
  rw [mul_comm p,mul_comm (change i p),mul_comm p,coeff_change,coeff_C_mul,
    pderiv_mul,AddMonoidAlgebra.coeff_add,add_apply,coeff_C_mul,coeff_C_mul,coeff_change,add_comm]

variable (e : J ≃ I ⊕ T) (u : I → MvPolynomial S K)

/-- Write a mixed polynomial with the untested variables outside. -/
def separate : MvPolynomial J K →+* MvPolynomial T (MvPolynomial S K) :=
  eval₂Hom (C.comp C) ((Sum.elim (C ∘ u) X) ∘ e)

theorem separate_X (j : J) :
    separate e u (X j) = Sum.elim (C ∘ u) X (e j) := eval₂Hom_X' _ _ _

theorem separate_C (c : K) :
    separate e u (C c) = C (C c) := eval₂Hom_C _ _ _

theorem chart_val (p : MvPolynomial S K) :
    (coordField K a).val.toRingHom (chart K a p) = aeval a p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [chart,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X]
    simp only [chart,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
    rfl

theorem separate_val (p : MvPolynomial J K) (h : aeval a ∘ u = x) :
    map (coordField K a).val.toRingHom (map (chart K a) (separate e u p)) =
      plug K e x p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [separate_C,map_C,map_C,chart_val,aeval_C,plug_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,hp,map_mul,separate_X,plug_X]
    cases e j with
    | inl k => simp only [Sum.elim_inl,Function.comp_apply,map_C,chart_val]; rw [← h]; rfl
    | inr k => rw [Sum.elim_inr,map_X,map_X,Sum.elim_inr]

theorem separate_eval (p : MvPolynomial J K) (h : aeval a ∘ u = x) :
    aeval y (map (chart K a) (separate e u p)) = aeval ((Sum.elim x y) ∘ e) p := by
  rw [← eval_plug,← separate_val e u p h,eval_map]; rfl

variable [Fintype J]

theorem separate_chain (p : MvPolynomial J K) (h : aeval a ∘ u = x)
    {v : I → L} (hv : ∀ k, v k = aeval a (pderiv i (u k))) :
    aeval y (map (chart K a) (change i (separate e u p))) =
      Incidence.gradient ((Sum.elim x y) ∘ e) p ((Sum.elim v 0) ∘ e) := by
  classical
  let z := Sum.elim x y ∘ e
  let w := Sum.elim v (0 : T → L) ∘ e
  change _ = ∑ j, aeval z (pderiv j p) * w j
  induction p using MvPolynomial.induction_on with
  | C c => simp only [separate_C,change_C,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add,change_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have one : ∑ k, aeval z (pderiv k (X j : MvPolynomial J K)) * w k = w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        rw [pderiv_X_of_ne (Ne.symm hk),map_zero,zero_mul]
      simp
    have expand : ∑ k, aeval z (pderiv k (p*X j)) * w k =
        (∑ k, aeval z (pderiv k p) * w k) * z j + aeval z p * w j := by
      simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
      rw [← one,Finset.sum_mul,Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [expand,← hp,map_mul,separate_X]
    simp only [z,w,Function.comp_apply]
    cases e j with
    | inl k =>
      simp only [Sum.elim_inl,Function.comp_apply,change_mul_C,map_add,map_mul,map_C,
        aeval_C,separate_eval e u p h]
      have eq := congrFun h k
      change aeval a (u k) = x k at eq
      change _ * (coordField K a).val.toRingHom (chart K a (u k)) + _ *
        (coordField K a).val.toRingHom (chart K a (pderiv i (u k))) = _
      rw [chart_val,chart_val,eq,hv]
    | inr k =>
      simp only [Sum.elim_inr,change_X,map_mul,map_X,aeval_X,Pi.zero_apply,mul_zero,add_zero]

end ThreePlane.Exchange.CutField
