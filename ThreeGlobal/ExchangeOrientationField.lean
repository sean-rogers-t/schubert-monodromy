module

public import ThreeGlobal.ExchangeOrientation
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Branch MvPolynomial

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L] {x : I → L}

namespace CutField

private theorem finite_divisors {p : MvPolynomial T L} (hp : p ≠ 0) (d : T →₀ ℕ) :
    Set.Finite {q : MvPolynomial T L | q ∣ p ∧ q.coeff d = 1} := by
  classical
  let := Fintype.ofFinite (Associates (MvPolynomial T L))ˣ
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd (Associates.mk p) (Associates.mk_ne_zero.mpr hp)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun q => (⟨Associates.mk q.val,Associates.mk_dvd_mk.mpr q.property.1⟩ :
    {z // z ∣ Associates.mk p}))
  intro q r eq
  obtain ⟨u,hu⟩ := Associates.mk_eq_mk_iff_associated.mp
    (show Associates.mk q.val = Associates.mk r.val from congrArg Subtype.val eq)
  obtain ⟨a,_,e⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [e,mul_comm] at hu
  have co := congrArg (fun w : MvPolynomial T L => w.coeff d) hu
  rw [coeff_C_mul,q.property.2,r.property.2,mul_one] at co
  apply Subtype.ext
  simpa [co] using hu

private theorem fixed_coeff {v : coordField K x} (σ : L ≃ₐ[K] L)
    (h : ∀ i, σ (x i) = x i) : σ v.val = v.val := by
  let F := coordField K x
  have eq : σ.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    exact h i
  exact DFunLike.congr_fun eq v

private theorem fixed_map (p : MvPolynomial T (coordField K x)) (σ : L ≃ₐ[K] L)
    (h : ∀ i, σ (x i) = x i) :
    map σ.toRingEquiv.toRingHom (map (coordField K x).val.toRingHom p) =
      map (coordField K x).val.toRingHom p := by
  ext i
  rw [coeff_map,coeff_map]
  exact fixed_coeff (v := p.coeff i) σ h

private theorem algebraic_factor [IsAlgClosed L] {p : MvPolynomial T (coordField K x)}
    (hp : p ≠ 0) {q : MvPolynomial T L}
    (hq : q ∣ map (coordField K x).val.toRingHom p)
    {d : T →₀ ℕ} (hd : q.coeff d = 1) (j : T →₀ ℕ) :
    IsAlgebraic (coordField K x) (q.coeff j) := by
  have np := (map_ne_zero_iff _ (map_injective (coordField K x).val.toRingHom
    (coordField K x).val.injective)).mpr hp
  apply ThreePlane.Moving.algebraic_of_finite_orbit' x
  apply ((finite_divisors np d).image (fun v => v.coeff j)).subset
  rintro _ ⟨σ,hσ,rfl⟩
  refine ⟨map σ.toRingEquiv.toRingHom q,⟨?_,?_⟩,coeff_map _ q j⟩
  · simpa only [fixed_map p σ hσ] using map_dvd (map σ.toRingEquiv.toRingHom) hq
  rw [coeff_map,hd,map_one]

theorem unit_of_map {F E : Type} [Field F] [Field E] (i : F →+* E)
    {p : MvPolynomial T F} (h : IsUnit (map i p)) : IsUnit p := by
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp h
  have co : i (p.coeff 0) = c := by classical rw [← coeff_map,he,coeff_C,ite_eq_left rfl]
  rw [← co,← map_C] at he
  rw [map_injective i i.injective he]
  exact (isUnit_iff_ne_zero.mpr (fun e => hc.ne_zero (by rw [← co,e,map_zero]))).map C

theorem irreducible_of_map {F E : Type} [Field F] [Field E] (i : F →+* E)
    {p : MvPolynomial T F} (h : Irreducible (map i p)) : Irreducible p := by
  refine ⟨fun hp => h.not_isUnit (hp.map _),?_⟩
  intro u v e
  exact (h.isUnit_or_isUnit ((congrArg (map i) e).trans (map_mul _ _ _))).imp
    (unit_of_map i) (unit_of_map i)

variable {F : IntermediateField K L}

private theorem normalized [CharZero K] [IsAlgClosed L]
    (le : coordField K x ≤ F)
    (desc : ∀ z ∈ F, IsAlgebraic (coordField K x) z → z ∈ coordField K x)
    {p : MvPolynomial T (coordField K x)} (hp : Irreducible p) {u v : MvPolynomial T F}
    (eq : map (IntermediateField.inclusion le).toRingHom p = u*v)
    {d : T →₀ ℕ} (hd : u.coeff d = 1) : IsUnit u ∨ IsUnit v := by
  let j := F.val.toRingHom
  have e : map (coordField K x).val.toRingHom p = map j u * map j v := by
    rw [← map_mul,← eq,map_map]
    rfl
  have hu : map j u ∈ Set.range (map (coordField K x).val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hz
    have ha := algebraic_factor hp.ne_zero (show map j u ∣ _ from ⟨_,e⟩)
      (show (map j u).coeff d = 1 by rw [coeff_map,hd,map_one]) a
    rw [coeff_map] at ha ⊢
    exact ⟨⟨_,desc _ (u.coeff a).property ha⟩,rfl⟩
  obtain ⟨w,hw⟩ := hu
  have hv : map j v ∈ Set.range (map (coordField K x).val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hz
    suffices h : (map j v).coeff a ∈ coordField K x from ⟨⟨_,h⟩,rfl⟩
    apply Residual.mem_coord_of_fixed
    intro σ hσ
    have ne : map j u ≠ 0 := by
      intro h
      have m := congrArg (fun q : MvPolynomial T L => q.coeff d) h
      simp [coeff_map,hd] at m
    have k := fixed_map p σ hσ
    rw [e,map_mul,← hw,fixed_map w σ hσ] at k
    have h := mul_left_cancel₀ (hw.symm ▸ ne) k
    exact (coeff_map _ _ _).symm.trans (congrArg (fun q : MvPolynomial T L => q.coeff a) h)
  obtain ⟨z,hz⟩ := hv
  have ep : p = w*z := by
    apply map_injective (coordField K x).val.toRingHom (coordField K x).val.injective
    rw [map_mul,hw,hz,e]
  rcases hp.isUnit_or_isUnit ep with h|h
  · left
    apply unit_of_map j
    rw [← hw]
    exact h.map _
  right
  apply unit_of_map j
  rw [← hz]
  exact h.map _

/-- An irreducible polynomial stays irreducible after a field extension
inside the overfield which introduces no new algebraic scalars. -/
theorem irreducible [CharZero K] [IsAlgClosed L]
    (le : coordField K x ≤ F)
    (desc : ∀ z ∈ F, IsAlgebraic (coordField K x) z → z ∈ coordField K x)
    {p : MvPolynomial T (coordField K x)} (hp : Irreducible p) :
    Irreducible (map (IntermediateField.inclusion le).toRingHom p) := by
  refine ⟨fun h => hp.not_isUnit (unit_of_map _ h),?_⟩
  intro u v eq
  have nu : u ≠ 0 := by
    intro e
    apply hp.ne_zero
    apply map_injective (IntermediateField.inclusion le).toRingHom
      (IntermediateField.inclusion le).injective
    rw [eq,e,zero_mul,map_zero]
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero nu
  have h := normalized le desc hp (u := C (u.coeff d)⁻¹ * u) (v := C (u.coeff d) * v)
    (by rw [eq,mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul])
    (d := d) (by rw [coeff_C_mul,inv_mul_cancel₀ hd])
  exact h.imp isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right


/-- A vanishing prime factor at a zero of a nonzero polynomial. -/
private theorem prime_at {y : T → L} (P : MvPolynomial T L)
    (hn : P ≠ 0) (hy : eval y P = 0) :
    ∃ q : MvPolynomial T L, Prime q ∧ q ∣ P ∧ eval y q = 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ a u => exact ((u.map (eval y)).ne_zero hy).elim
  | h₃ a p h hp ih =>
    rw [map_mul,mul_eq_zero] at hy
    rcases hy with hy | hy
    · exact ⟨p,hp,dvd_mul_right _ _,hy⟩
    obtain ⟨q,k,l,e⟩ := ih h hy
    exact ⟨q,k,l.trans (dvd_mul_left _ _),e⟩

private theorem prime_normalized {y : T → L} (P : MvPolynomial T L)
    (hn : P ≠ 0) (hy : eval y P = 0) :
    ∃ q : MvPolynomial T L, Prime q ∧ q ∣ P ∧ eval y q = 0 ∧ ∃ d, q.coeff d = 1 := by
  obtain ⟨q,hq,⟨r,e⟩,yq⟩ := prime_at P hn hy
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero hq.ne_zero
  have u : IsUnit (C (q.coeff d)⁻¹ : MvPolynomial T L) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hd)).map C
  refine ⟨_,(prime_isUnit_mul u).mpr hq,⟨C (q.coeff d) * r,?_⟩,?_,d,?_⟩
  · rw [mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul,e]
  · rw [map_mul,yq,mul_zero]
  rw [coeff_C_mul,inv_mul_cancel₀ hd]

private theorem ev_fixed {y : T → L} (σ : L ≃ₐ[K] L)
    (hy : ∀ i, σ (y i) = y i) (p : MvPolynomial T L) :
    eval y (map σ.toRingEquiv.toRingHom p) = σ (eval y p) := by
  let f := σ.toRingEquiv.toRingHom
  change eval y (map f p) = f (eval y p)
  rw [eval_map,eval₂_comp,show f ∘ y = y from funext hy]

private theorem smooth_dvd {P q : MvPolynomial T L} {y : T → L}
    (s : ∃ i, eval y (pderiv i P) ≠ 0) (h : Prime q) (d : q ∣ P) (e : eval y q = 0)
    (σ : L ≃ₐ[K] L) (hy : ∀ i, σ (y i) = y i)
    (hf : map σ.toRingEquiv.toRingHom P = P) :
    q ∣ map σ.toRingEquiv.toRingHom q := by
  obtain ⟨r,rfl⟩ := d
  obtain ⟨i,hi⟩ := s
  have k : q ∣ map σ.toRingEquiv.toRingHom (q*r) := by rw [hf]; exact dvd_mul_right _ _
  rw [map_mul] at k
  apply (h.dvd_or_dvd k).resolve_right
  intro bad
  have z := map_dvd (eval y) bad
  rw [e,zero_dvd_iff,ev_fixed σ hy] at z
  have zr := σ.injective (z.trans (map_zero σ).symm)
  exact hi (by rw [pderiv_mul,map_add,map_mul,map_mul,e,zr,zero_mul,mul_zero,add_zero])

private theorem smooth_fixed {P q : MvPolynomial T L} {y : T → L} {d : T →₀ ℕ}
    (s : ∃ i, eval y (pderiv i P) ≠ 0) (h : Prime q) (l : q ∣ P) (e : eval y q = 0)
    (hd : q.coeff d = 1) (σ : L ≃ₐ[K] L) (hy : ∀ i, σ (y i) = y i)
    (hf : map σ.toRingEquiv.toRingHom P = P)
    (hf' : map σ.symm.toRingEquiv.toRingHom P = P) :
    map σ.toRingEquiv.toRingHom q = q := by
  have inv (z : L) (hz : σ z = z) : σ.symm z = z := σ.symm_apply_eq.mpr hz.symm
  have v := map_dvd (map σ.toRingEquiv.toRingHom)
    (smooth_dvd s h l e σ.symm (fun i => inv _ (hy i)) hf')
  have back : Function.LeftInverse σ.toRingEquiv.toRingHom σ.symm.toRingEquiv.toRingHom :=
    fun a => σ.apply_symm_apply a
  rw [map_leftInverse back q] at v
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd (smooth_dvd s h l e σ hy hf) v
  obtain ⟨a,_,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [eq,mul_comm] at hu
  have co := congrArg (fun w : MvPolynomial T L => w.coeff d) hu
  rw [coeff_C_mul,coeff_map,hd,map_one,mul_one] at co
  simpa only [co,map_one,one_mul] using hu.symm

/-- Every automorphism over the x-coordinates can be matched on
algebraic scalars while fixing the specified y-coordinates. -/
def Matches (K : Type) [Field K] [Algebra K L] (x : I → L) (y : T → L) : Prop :=
  ∀ σ : L ≃ₐ[K] L, (∀ i, σ (x i) = x i) → ∃ τ : L ≃ₐ[K] L,
    (∀ i, τ (x i) = x i) ∧ (∀ j, τ (y j) = y j) ∧
      ∀ z, IsAlgebraic (coordField K x) z → τ z = σ z

/-- An irreducible equation remains irreducible over the entire closed
overfield if its smooth point can be fixed by such lifts. The point
may have transcendental coordinates over the base field. -/
theorem absolute [CharZero K] [IsAlgClosed L] {y : T → L}
    (matchers : Matches K x y) {p : MvPolynomial T (coordField K x)}
    (hp : Irreducible p)
    (hy : eval y (map (coordField K x).val.toRingHom p) = 0)
    (s : ∃ i, eval y (pderiv i (map (coordField K x).val.toRingHom p)) ≠ 0) :
    Irreducible (map (coordField K x).val.toRingHom p) := by
  let j := (coordField K x).val.toRingHom
  have inj := map_injective (σ := T) j j.injective
  obtain ⟨q,hq,l,e,d,hd⟩ := prime_normalized (map j p)
    ((map_ne_zero_iff _ inj).mpr hp.ne_zero) hy
  have hu : q ∈ Set.range (map j) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hz
    suffices h : q.coeff a ∈ coordField K x from ⟨⟨_,h⟩,rfl⟩
    apply Residual.mem_coord_of_fixed
    intro σ hσ
    obtain ⟨τ,hx,ey,b⟩ := matchers σ hσ
    have hx' (i) : τ.symm (x i) = x i := τ.symm_apply_eq.mpr (hx i).symm
    have eq := smooth_fixed s hq l e hd τ ey (fixed_map p τ hx) (fixed_map p τ.symm hx')
    rw [← b _ (algebraic_factor hp.ne_zero l hd a)]
    exact (coeff_map τ.toRingEquiv.toRingHom q a).symm.trans
      (congrArg (fun r : MvPolynomial T L => r.coeff a) eq)
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨r,eq⟩ := l
  have hr : r ∈ Set.range (map j) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hz
    suffices h : r.coeff a ∈ coordField K x from ⟨⟨_,h⟩,rfl⟩
    apply Residual.mem_coord_of_fixed
    intro σ hσ
    have k := fixed_map p σ hσ
    change map σ.toRingEquiv.toRingHom (map j p) = map j p at k
    rw [eq,map_mul,fixed_map u σ hσ] at k
    exact (coeff_map _ _ _).symm.trans
      (congrArg (fun r : MvPolynomial T L => r.coeff a) (mul_left_cancel₀ hq.ne_zero k))
  obtain ⟨v,rfl⟩ := hr
  have hv := (hp.isUnit_or_isUnit (inj (eq.trans (map_mul _ _ _).symm))).resolve_left
    (fun h => hq.not_isUnit (h.map _))
  change Irreducible (map j p)
  rw [eq]
  exact ((prime_mul_isUnit (hv.map (map j))).mpr hq).irreducible

end CutField


end ThreePlane.Exchange
