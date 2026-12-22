module

public import Schubert.BHolSectionInc

@[expose] public section

/-!
# Raising the allowed pole degree without changing the leading terms

The multiplier (p − b + 1)^(m − n) is monic and equals one over b.
Its derivative also vanishes in the local coordinate at a ramified
point above b, so both the evaluations and the required jets persist.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d n m : ℕ} (C : Cover Y d)

def multiplier (b : ℂ) (r : ℕ) (y : Y) : ℂ := (C.p y).elim 1 (fun z => z - b + 1) ^ r

theorem multiplier_finite (b : ℂ) (r : ℕ) (y : Y) {z : ℂ} (hy : C.p y = ↑z) :
    C.multiplier b r y = (z - b + 1) ^ r := by rw [multiplier,hy]; rfl

theorem multiplier_inf (b : ℂ) (r : ℕ) (y : Y) (hy : C.p y = ∞) :
    C.multiplier b r y = 1 := by simp [multiplier,hy]

theorem exists_affine (y : Y) (hy : C.p y ≠ ∞) : ∃ z : ℂ, C.p y = ↑z := by
  cases h : C.p y with
  | infty => exact (hy h).elim
  | coe z => exact ⟨z,rfl⟩

private theorem change_infinity (b t : ℂ) (ht : t ≠ 0) (le : n ≤ m) (v : ℂ) :
    (1 + t * (1 - b)) ^ (m-n) * (t^n * v) = t^m * ((t⁻¹ - b + 1) ^ (m-n) * v) := by
  have id : 1 + t * (1 - b) = t * (t⁻¹ - b + 1) := by
    rw [mul_add,mul_sub,mul_sub,mul_inv_cancel₀ ht]
    ring
  rw [id,mul_pow]
  calc
    _ = t^(m-n) * t^n * ((t⁻¹ - b + 1) ^ (m-n) * v) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel le]

def shift (b : ℂ) (le : n ≤ m) : C.sec n →ₗ[ℂ] C.sec m where
  toFun f := ⟨fun y => C.multiplier b (m-n) y * f.val y,by
    constructor
    · intro y hy
      obtain ⟨z,hz⟩ := C.exists_affine y hy
      have a : AnalyticAt ℂ (fun t : ℂ => (z + t ^ C.e y - b + 1) ^ (m-n)) 0 := by
        fun_prop
      apply (a.fun_mul (f.property.1 y hy)).congr
      filter_upwards [C.finite y z hz] with t ht
      rw [Function.comp_apply,Function.comp_apply,C.multiplier_finite b _ _ ht]
    intro y hy
    have a : AnalyticAt ℂ (fun t : ℂ => (1 + t * (1-b)) ^ (m-n)) 0 := by fun_prop
    apply (a.fun_mul (C.germ_analytic f y hy)).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (C.infinite y hy)] with t ht
    by_cases z : t = 0
    · simp [z,C.multiplier_inf b _ y hy]
    simp only [germ,ite_eq_right z,C.multiplier_finite b _ _ (ht z)]
    exact change_infinity b t z le _⟩
  map_add' f g := by
    ext y
    exact mul_add _ _ _
  map_smul' c f := by
    ext y
    exact mul_left_comm _ _ _

theorem shift_apply (b : ℂ) (le : n ≤ m) (f : C.sec n) (y : Y) :
    (C.shift b le f).val y = C.multiplier b (m-n) y * f.val y := rfl

theorem shift_inf (b : ℂ) (le : n ≤ m) (f : C.sec n) (y : Y) (hy : C.p y = ∞) :
    (C.shift b le f).val y = f.val y := by
  rw [shift_apply,multiplier_inf _ _ _ _ hy,one_mul]

theorem shift_fiber (b : ℂ) (le : n ≤ m) (f : C.sec n) (y : Y) (hy : C.p y = ↑b) :
    (C.shift b le f).val y = f.val y := by
  rw [shift_apply,multiplier_finite _ _ _ _ hy,sub_self,zero_add,one_pow,one_mul]

theorem shift_ram (b : ℂ) (le : n ≤ m) (f : C.sec n) (y : Y) (hy : C.p y = ↑b)
    (hr : C.e y = 2) :
    deriv ((C.shift b le f).val ∘ C.s y) 0 = deriv (f.val ∘ C.s y) 0 := by
  have h : HasDerivAt (fun t : ℂ => (t^2 + 1) ^ (m-n)) 0 0 := by
    simpa using! (((hasDerivAt_pow 2 (0:ℂ)).add_const 1).pow (m-n))
  have prod := h.mul (C.analytic_comp f y hy).differentiableAt.hasDerivAt
  have eq : ((C.shift b le f).val ∘ C.s y) =ᶠ[𝓝 0]
      (fun t : ℂ => (t^2 + 1) ^ (m-n)) * (f.val ∘ C.s y) := by
    filter_upwards [C.finite y b hy] with t ht
    rw [Pi.mul_apply,Function.comp_apply,shift_apply,multiplier_finite _ _ _ _ ht,hr,add_sub_cancel_left]
    rfl
  rw [eq.deriv_eq,prod.deriv]
  simp

end Schubert.BHol.Cover

