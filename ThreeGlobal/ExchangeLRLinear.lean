module

public import ThreeGlobal.ExchangeLRChart
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Coordinates of rank-two quotients and normalized representatives. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}
variable {M N : Mat n} {p r : Anchor n ι} {u v : Point n ι} {x : Data n q d}

theorem U_ext {a b : U} (h : a 0 = b 0) (k : a 1 = b 1) : a = b := by
  funext i
  fin_cases i
  · exact h
  · exact k

theorem U_ne {a : U} (h : a ≠ 0) : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  by_cases u : a 0 = 0
  · exact .inr (fun v => h (U_ext u v))
  exact .inl u

@[simp] theorem det_self (a : U) : det a a = 0 := by simp [det,mul_comm]
@[simp] theorem det_zero (a : U) : det a 0 = 0 := by simp [det]
@[simp] theorem zero_det (a : U) : det 0 a = 0 := by simp [det]

theorem swap_det (a b : U) : det a b = -det b a := by unfold det; ring

theorem det_scale (t : ℂ) (a b : U) : det (t • a) b = t * det a b := by
  simp only [det,Pi.smul_apply,smul_eq_mul]
  ring

theorem collinear {a b : U} (ha : a ≠ 0) (h : det a b = 0) :
    ∃ c : ℂ, b = c • a := by
  have e := sub_eq_zero.mp h
  rcases U_ne ha with k|k
  · refine ⟨b 0 / a 0,U_ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ k]
    · simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
      simpa only [mul_comm] using e
  refine ⟨b 1 / a 1,U_ext ?_ ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
    simpa only [mul_comm] using e.symm
  simp [div_mul_cancel₀ _ k]

theorem det_trans {a b c : U} (hb : b ≠ 0) (h : det b a = 0) (g : det b c = 0) :
    det a c = 0 := by
  obtain ⟨r,rfl⟩ := collinear hb h
  rw [det_scale,g,mul_zero]

theorem det_test {a : U} (h : ∀ b, det a b = 0) : a = 0 := by
  have x := h (pin 1)
  have y := h (pin 0)
  apply U_ext <;> simp [det,pin] at * <;> assumption

theorem pin_det : det (pin 0) (pin 1) = 1 := by simp [det,pin]

def lin (M : Mat n) : V n →ₗ[ℂ] U where
  toFun := col M
  map_add' x y := by ext i; simp [col,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [col,Finset.mul_sum,mul_left_comm]

theorem lin_apply (M : Mat n) (x : V n) : lin M x = col M x := rfl

@[simp] theorem lin_basis (M : Mat n) (j : Fin n) : lin M (Pi.single j 1) = M j := by
  ext i
  simp [lin_apply,col,Pi.single_apply]

abbrev ker (M : Mat n) := LinearMap.ker (lin M)

theorem mem_ker {z : V n} : z ∈ ker M ↔ col M z = 0 := Iff.rfl

def expose (p : Fin 2 → Fin n) (y : U) : V n :=
  y 0 • Pi.single (p 0) 1 + y 1 • Pi.single (p 1) 1

theorem lin_expose (M : Mat n) (p : Fin 2 → Fin n) (y : U) :
    lin M (expose p y) = y 0 • M (p 0) + y 1 • M (p 1) := by
  simp [expose]

theorem Normal.section_eq (h : Normal p u) (y : U) : lin u.1 (expose p.1 y) = y := by
  rw [lin_expose,h.1,h.1]
  apply U_ext <;> simp [pin]

theorem Normal.surj (h : Normal p u) : Function.Surjective (lin u.1) :=
  fun y => ⟨_,h.section_eq y⟩

theorem Normal.remainder (h : Normal p u) (z : V n) : z - expose p.1 (lin u.1 z) ∈ ker u.1 :=
  LinearMap.mem_ker.mpr (by rw [map_sub,h.section_eq,sub_self])

theorem Normal.mark (h : Normal p u) (i : ι) : u.2 i ≠ 0 := by
  intro e
  have := h.2 i
  simp [e] at this

theorem Normal.codim (h : Normal p u) : finrank ℂ (ker u.1) + 2 = n := by
  have e := (lin u.1).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.surj,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin,add_comm] at e
  exact e


def test (M : Mat n) (a : U) : V n →ₗ[ℂ] ℂ where
  toFun x := det a (lin M x)
  map_add' x y := by simp only [map_add,det,Pi.add_apply]; ring
  map_smul' t z := by
    simp only [map_smul,det,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem Normal.mem (h : Normal p u) (s : Solved x u) : ker u.1 ∈ Planes x := by
  refine ⟨h.codim,fun j => s.1 j,fun i => ⟨LinearMap.ker (test u.1 (u.2 i)),?_,?_,?_⟩⟩
  · intro z hz
    change det _ (lin u.1 z) = 0
    rw [LinearMap.mem_ker.mp hz,det_zero]
  · intro e
    apply h.mark i
    apply det_test
    intro y
    obtain ⟨z,rfl⟩ := h.surj y
    exact LinearMap.mem_ker.mp (show z ∈ LinearMap.ker (test u.1 (u.2 i)) by simp [e])
  exact fun j => s.2 i j

theorem Normal.same (h : Normal p u) (t : Normal p v) (e : ker u.1 = ker v.1) : u.1 = v.1 := by
  funext j
  have g := h.remainder (Pi.single j 1)
  rw [e,LinearMap.mem_ker,map_sub,t.section_eq,lin_basis,lin_basis] at g
  exact (sub_eq_zero.mp g).symm

end ThreePlane.Compute.LR.Chart
