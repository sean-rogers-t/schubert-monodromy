module

public import ThreeGlobal.ExchangeOrientationMixed
public import ThreeCover.Differential

/-!
# Projective descent from a single marked relation

Differentiate only the chart coefficients. Once this polynomial
vanishes at the opposite family, primality over the pointed field and
height at most one imply proportionality. In characteristic zero every
reduced coefficient ratio omits all directions so tested.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open Branch MvPolynomial ThreePlane.Cover

variable {K L S T : Type} [Field K] [Field L] [Algebra K L]
  {a : S → L} {y : T → L}

/-- Divisibility forces a polynomial to omit a variable. -/
theorem omit_var [CharZero K] {p : MvPolynomial S K} {i : S}
    (h : p ∣ pderiv i p) : i ∉ p.vars := by
  intro hi
  have e := mem_vars_iff_degreeOf_ne_zero.mp hi
  have ne := partial_nonzero e
  have lt := partial_strict e
  obtain ⟨q,k⟩ := h
  rw [k] at ne lt
  rw [degreeOf_mul_eq (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at lt
  omega

theorem reduce_ratios [CharZero K] {p q : MvPolynomial S K} {A : Set S}
    (nq : q ≠ 0)
    (h : ∀ i ∈ A, pderiv i p * q = pderiv i q * p) :
    ∃ u v w : MvPolynomial S K, v ≠ 0 ∧ w * u = p ∧ w * v = q ∧
      ∀ i ∈ A, i ∉ u.vars ∧ i ∉ v.vars := by
  obtain ⟨u,v,w,rel,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' p q nq
  refine ⟨u,v,w,right_ne_zero_of_mul nq,rfl,rfl,?_⟩
  intro i hi
  have hw := left_ne_zero_of_mul nq
  have d : pderiv i u * v = pderiv i v * u := by
    apply mul_left_cancel₀ (mul_ne_zero hw hw)
    have eq := h i hi
    rw [pderiv_mul,pderiv_mul] at eq
    linear_combination eq
  exact ⟨omit_var (rel.dvd_of_dvd_mul_right (d.symm ▸ dvd_mul_left _ _)),
    omit_var (rel.symm.dvd_of_dvd_mul_right (d ▸ dvd_mul_left _ _))⟩

/-- Take a partial derivative of the coefficients, leaving the
indeterminates of the opposite family fixed. -/
def change (i : S) (p : MvPolynomial T (MvPolynomial S K)) :
    MvPolynomial T (MvPolynomial S K) :=
  .ofCoeff (Finsupp.mapRange (pderiv i) (map_zero _) (AddMonoidAlgebra.coeff p))

theorem coeff_change (i : S) (p : MvPolynomial T (MvPolynomial S K)) (d : T →₀ ℕ) :
    (change i p).coeff d = pderiv i (p.coeff d) := rfl

theorem proportional {F : Type} [Field F] {p q : MvPolynomial T F}
    (np : p ≠ 0) (dvd : p ∣ q) (sub : q.support ⊆ p.support) :
    ∃ c : F, q = C c * p := by
  by_cases nq : q = 0
  · exact ⟨0,by rw [nq,map_zero,zero_mul]⟩
  obtain ⟨b,h⟩ := dvd
  have deg := totalDegree_le_of_support_subset sub
  rw [h] at deg nq
  rw [totalDegree_mul_of_isDomain np (right_ne_zero_of_mul nq)] at deg
  have v : b.totalDegree = 0 := by omega
  exact ⟨_,h.trans ((mul_comm _ _).trans (congrArg (· * p) (totalDegree_eq_zero_iff_eq_C.mp v)))⟩

theorem marked_ideal {F : Type} [Field F] [Algebra F L] {p : MvPolynomial T F}
    (ht : (entryIdeal F y).height ≤ 1) (hp : Irreducible p) (hy : aeval y p = 0) :
    entryIdeal F y = Ideal.span {p} := by
  have := entryIdeal_principal_of_height_le_one ht
  obtain ⟨u,hu⟩ := Submodule.IsPrincipal.principal (entryIdeal F y)
  change entryIdeal F y = Ideal.span {u} at hu
  have mem : p ∈ entryIdeal F y := hy
  rw [hu,Ideal.mem_span_singleton] at mem
  obtain ⟨v,hv⟩ := mem
  have nv := (hp.isUnit_or_isUnit hv).resolve_left (fun h =>
    (RingHom.ker_isPrime _).ne_top (hu.trans (Ideal.span_singleton_eq_top.mpr h)))
  rw [hu,hv,Ideal.span_singleton_mul_right_unit nv]

def chart (K : Type) [Field K] [Algebra K L] (a : S → L) :
    MvPolynomial S K →+* coordField K a :=
  (aeval (fieldEntries K a)).toRingHom

theorem chart_inj (ha : AlgebraicIndependent K a) : Function.Injective (chart K a) := by
  exact algebraicIndependent_iff_injective_aeval.mp
    (AlgebraicIndependent.of_comp (coordField K a).val ha)

theorem cross (ha : AlgebraicIndependent K a)
    (p : MvPolynomial T (MvPolynomial S K))
    (h : entryIdeal (coordField K a) y = Ideal.span {map (chart K a) p})
    (np : map (chart K a) p ≠ 0)
    (i : S) (v : aeval y (map (chart K a) (change i p)) = 0) (d e : T →₀ ℕ) :
    pderiv i (p.coeff d) * p.coeff e = pderiv i (p.coeff e) * p.coeff d := by
  have mem : map (chart K a) (change i p) ∈ entryIdeal (coordField K a) y := v
  rw [h,Ideal.mem_span_singleton] at mem
  have sub : (map (chart K a) (change i p)).support ⊆ (map (chart K a) p).support := by
    intro t ht
    rw [mem_support_iff,coeff_map,coeff_change] at ht
    rw [mem_support_iff,coeff_map]
    intro k
    have zero := chart_inj ha (k.trans (map_zero _).symm)
    exact ht (by rw [zero,map_zero,map_zero])
  obtain ⟨c,hc⟩ := proportional np mem sub
  have k (t : T →₀ ℕ) :
      chart K a (pderiv i (p.coeff t)) = c * chart K a (p.coeff t) := by
    rw [← coeff_change,← coeff_map,hc,coeff_C_mul,coeff_map]
  apply chart_inj ha
  rw [map_mul,map_mul,k,k]
  ring

end ThreePlane.Exchange.CutField
