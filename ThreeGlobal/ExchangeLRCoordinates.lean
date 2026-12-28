module

public import ThreeGlobal.ExchangeLRLinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.LinearCombination

/-! Rewriting quotient columns using any nonzero two-column minor. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}
variable {M N : Mat n} {p r : Anchor n ι} {u v : Point n ι} {x : Data n q d}

def coords (a b z : U) : U := ![det z b / det a b, det a z / det a b]

theorem coords_zero (a b : U) : coords a b 0 = 0 := by
  apply U_ext <;> simp [coords]

theorem expand (a b z : U) (h : det a b ≠ 0) :
    (coords a b z) 0 • a + (coords a b z) 1 • b = z := by
  apply U_ext <;> simp [coords] <;> field_simp <;> unfold det <;> ring

theorem lin_combine {z w : V n} (M : Mat n) (y : U) (e : det (lin M z) (lin M w) ≠ 0) :
    ∃ u v : ℂ, lin M (u • z + v • w) = y := by
  exact ⟨(coords (lin M z) (lin M w) y) 0,(coords (lin M z) (lin M w) y) 1,
    by rw [map_add,map_smul,map_smul,expand _ _ _ e]⟩

theorem pair_zero (h : ker M ∈ Planes x) (i : ι) (j l : Fin (d i + 1)) :
    det (col M (x (.inr ⟨i,j⟩))) (col M (x (.inr ⟨i,l⟩))) = 0 := by
  obtain ⟨L,le,proper,t⟩ := h.2.2 i
  by_contra bad
  apply proper
  apply top_unique
  intro z _
  obtain ⟨r,s,e⟩ := lin_combine (z := x (.inr ⟨i,j⟩)) (w := x (.inr ⟨i,l⟩)) M (lin M z) bad
  have h1 := le (LinearMap.mem_ker.mpr (show lin M
      (z - (r • x (.inr ⟨i,j⟩) + s • x (.inr ⟨i,l⟩))) = 0 by
    rw [map_sub,e,sub_self]))
  exact (L.sub_mem_iff_left (L.add_mem (L.smul_mem r (t j)) (L.smul_mem s (t l)))).mp h1

def minor (a : Fin 2 → Fin n) (M : Mat n) := det (M (a 0)) (M (a 1))

def change (a : Fin 2 → Fin n) (M : Mat n) : Mat n :=
  fun j => coords (M (a 0)) (M (a 1)) (M j)

theorem change_apply (a : Fin 2 → Fin n) (M : Mat n) (z : V n) :
    lin (change a M) z = coords (M (a 0)) (M (a 1)) (lin M z) := by
  apply U_ext <;>
    simp [lin_apply,change,col,coords,det,div_eq_mul_inv,
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,sub_mul] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

variable {a : Fin 2 → Fin n}

theorem change_ker (h : minor a M ≠ 0) : ker (change a M) = ker M := by
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_ker,change_apply]
  constructor
  · intro g
    simpa [g] using (expand _ _ (lin M z) h).symm
  intro e
  rw [e,coords_zero]

theorem change_on (h : minor a M ≠ 0) : ∀ i, change a M (a i) = pin i := by
  intro i
  unfold minor at h
  fin_cases i <;> apply U_ext <;> simp [change,coords,h,pin]

theorem Normal.minor_self (h : Normal p u) : minor p.1 u.1 = 1 := by
  rw [minor,h.1,h.1,pin_det]

theorem Normal.minor_ne (h : Normal p u) (onto : Function.Surjective (lin N))
    (e : ker u.1 ≤ ker N) : minor p.1 N ≠ 0 := by
  have eq (z : V n) : lin N z = lin N (expose p.1 (lin u.1 z)) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp (e (h.remainder z)))
  obtain ⟨z,hz⟩ := onto (pin 0)
  obtain ⟨w,hw⟩ := onto (pin 1)
  intro bad
  have dh : det (lin N z) (lin N w) = 0 := by
    rw [eq z,eq w,lin_expose,lin_expose]
    simp only [minor,det,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at bad ⊢
    linear_combination ((lin u.1 z) 0 * (lin u.1 w) 1 - (lin u.1 z) 1 * (lin u.1 w) 0) * bad
  rw [hz,hw,pin_det] at dh
  exact one_ne_zero dh


end ThreePlane.Compute.LR.Chart
