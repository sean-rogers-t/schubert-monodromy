module

public import Schubert.BHolSectionShift

@[expose] public section

/-!
# Dividing a section by a linear polynomial on the base

At an unramified point over b the value must vanish. At a ramified
point the local polynomial is t², so both the value and first derivative
must vanish. At infinity the new leading coefficient is unchanged.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d n m : ℕ} (C : Cover Y d)

private theorem factor {F : ℂ → ℂ} {e : ℕ} (de : e = 1 ∨ e = 2)
    (an : AnalyticAt ℂ F 0) (van : F 0 = 0) (ram : e = 2 → deriv F 0 = 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ ∀ t, F t = t ^ e * U t := by
  have first (t : ℂ) : F t = t * dslope F 0 t := by
    simpa only [sub_zero,van,smul_eq_mul] using (sub_smul_dslope F 0 t).symm
  rcases de with rfl | rfl
  · exact ⟨_,an.dslope 0,fun t => by rw [pow_one,first]⟩
  have zero : dslope F 0 0 = 0 := by rw [dslope_same,ram rfl]
  refine ⟨_,(an.dslope 0).dslope 0,fun t => ?_⟩
  have second : dslope F 0 t = t * dslope (dslope F 0) 0 t := by
    simpa only [sub_zero,zero,smul_eq_mul] using (sub_smul_dslope (dslope F 0) 0 t).symm
  rw [first,second,pow_two,mul_assoc]

private theorem near_ne (y : Y) (b : ℂ) (hy : C.p y ≠ ↑b) :
    ∀ᶠ t in 𝓝 0, C.p (C.s y t) ≠ ↑b := by
  have tend : Tendsto (C.s y) (𝓝 0) (𝓝 y) := (C.param y).2.1.le
  exact tend.eventually (C.cont.continuousAt.eventually_ne hy)

theorem divide (b : ℂ) (f : C.sec (n+1))
    (van : ∀ y, C.p y = ↑b → f.val y = 0)
    (ram : ∀ y, C.p y = ↑b → C.e y = 2 → deriv (f.val ∘ C.s y) 0 = 0) :
    ∃ g : C.sec n, ∀ y, C.p y = ∞ → g.val y = f.val y := by
  choose u au eq using fun y (hy : C.p y = ↑b) =>
    factor (C.degree y) (C.analytic_comp f y hy)
      (by rw [Function.comp_apply,(C.param y).1,van y hy]) (ram y hy)
  let g (y : Y) := if h : C.p y = ↑b then u y h 0
    else (C.p y).elim (f.val y) (fun z => f.val y / (z-b))
  have inf (y : Y) (hy : C.p y = ∞) : g y = f.val y := by simp [g,hy]
  have away (y : Y) {z : ℂ} (hy : C.p y = ↑z) (ne : C.p y ≠ ↑b) :
      g y = f.val y / (z-b) := by
    rw [show g y = _ from dite_eq_right ne,hy]
    rfl
  refine ⟨⟨g,?bound⟩,inf⟩
  case bound =>
    constructor
    · intro y hy
      by_cases over : C.p y = ↑b
      · apply (au y over).congr
        filter_upwards [C.finite y b over] with t ht
        rw [Function.comp_apply]
        by_cases z : t = 0
        · simp [g,z,(C.param y).1,over]
        have ne : C.p (C.s y t) ≠ ↑b := by
          rw [ht,Ne,OnePoint.coe_eq_coe,add_eq_left]
          exact pow_ne_zero _ z
        have et := eq y over t
        rw [Function.comp_apply] at et
        rw [away _ ht ne,et,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero _ z)]
      obtain ⟨c,hc⟩ := C.exists_affine y hy
      have den : AnalyticAt ℂ (fun t : ℂ => c + t ^ C.e y - b) 0 := by fun_prop
      have nz : c + (0:ℂ)^C.e y - b ≠ 0 := by
        have h : c ≠ b := fun z => over (hc.trans (congrArg _ z))
        rcases C.degree y with e | e <;> simp [e,sub_ne_zero.mpr h]
      apply ((f.property.1 y hy).div den nz).congr
      filter_upwards [C.finite y c hc,C.near_ne y b over] with t ht nt
      exact (away _ ht nt).symm
    intro y hy
    have den : AnalyticAt ℂ (fun t : ℂ => 1 - t*b) 0 := by fun_prop
    apply ((C.germ_analytic f y hy).div den (by simp)).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (C.infinite y hy),
      C.near_ne y b (by rw [hy]; simp)] with t ht nt
    by_cases z : t = 0
    · simp [z,inf y hy]
    rw [Pi.div_apply,germ,ite_eq_right z,ite_eq_right z,away _ (ht z) nt]
    have e : 1 - t*b = t * (t⁻¹ - b) := by rw [mul_sub,mul_inv_cancel₀ z]
    rw [e,pow_succ',div_mul_eq_div_div,mul_assoc,mul_div_cancel_left₀ _ z,mul_div_assoc]

end Schubert.BHol.Cover

