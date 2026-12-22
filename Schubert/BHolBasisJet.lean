module

public import Schubert.BHolBasisDim
public import Schubert.BHolSectionDivide

@[expose] public section

/-!
# Independence at every finite fiber

Align heights at a fiber by multiplying by powers of the base function
p - b + 1. This preserves leading terms, values on the fiber, and first
derivatives at ramified points of the fiber. A relation on the fiber
can then be divided by p - b, lowering the maximum height used in it.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Finset
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

theorem fiber_point (b : ℂ) : ∃ y, C.p y = ↑b := by
  by_cases hb : b ∈ C.D
  · obtain ⟨y,p,_⟩ := (C.bad b).mp hb
    exact ⟨y,p⟩
  have h := C.size b
  rw [ite_eq_right hb,add_zero] at h
  obtain ⟨y⟩ := (Nat.card_pos_iff.mp (h.symm ▸ C.positive)).1
  exact ⟨y.val,y.property⟩

private theorem deriv_sum {n : ℕ} (g : Fin d → C.sec n) (v : Fin d → ℂ)
    {b : ℂ} {y : Y} (hy : C.p y = ↑b) :
    deriv ((∑ j, v j • g j : C.sec n).val ∘ C.s y) 0 =
      ∑ j, v j * deriv ((g j).val ∘ C.s y) 0 := by
  have h : HasDerivAt (∑ j, v j • ((g j).val ∘ C.s y))
      (∑ j, v j * deriv ((g j).val ∘ C.s y) 0) 0 := by
    apply HasDerivAt.sum
    intro j _
    exact (C.analytic_comp (g j) y hy).differentiableAt.hasDerivAt.const_smul (v j)
  rw [← h.deriv]
  congr 1
  funext t
  simp only [Function.comp_apply,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply]

variable {C} {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

namespace Least

theorem align (h : C.Least r f) (b : ℂ) (v : Fin d → ℂ) (N : ℕ)
    (hv : ∀ j, v j ≠ 0 → r j ≤ N) :
    ∃ g : C.sec N, C.lead g.val = ∑ j, v j • C.lead (f j) ∧
      (∀ y, C.p y = ↑b → g.val y = ∑ j, v j * f j y) ∧
      (∀ y, C.p y = ↑b → C.e y = 2 →
        deriv (g.val ∘ C.s y) 0 = ∑ j, v j * deriv (f j ∘ C.s y) 0) := by
  let G (j) : C.sec N :=
    if e : v j = 0 then 0 else C.shift b (hv j e) ⟨f j,h.mem j⟩
  refine ⟨∑ j, v j • G j,?_,?_,?_⟩
  · change C.leadMap N _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    by_cases hj : v j = 0
    · rw [hj,zero_smul,zero_smul]
    simp only [G,dite_eq_right hj,C.leadMap_shift]
  · intro y hy
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : v j = 0
    · rw [hj,zero_mul,zero_mul]
    simp only [G,dite_eq_right hj,C.shift_fiber _ _ _ _ hy]
  intro y hy ram
  rw [C.deriv_sum G v hy]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : v j = 0
  · rw [hj,zero_mul,zero_mul]
  simp only [G,dite_eq_right hj,C.shift_ram _ _ _ _ hy ram]

theorem jet_of_constant (h : C.Least r f)
    (h0 : ∀ g : C.sec 0, ∀ x y, g.val x = g.val y) :
    C.JetIndependent f := by
  intro b v van ram j
  by_contra ne
  let T := Finset.univ.filter (fun i => v i ≠ 0)
  have mem (i) : i ∈ T ↔ v i ≠ 0 := by simp [T]
  obtain ⟨i,hi,maxi⟩ := T.exists_max_image r ⟨j,(mem j).mpr ne⟩
  have ni := (mem i).mp hi
  have le (k) (hk : v k ≠ 0) : r k ≤ r i := maxi k ((mem k).mpr hk)
  obtain ⟨g,lg,vg,dg⟩ := h.align b v (r i) le
  have vg' (y) (hy : C.p y = ↑b) : g.val y = 0 := (vg y hy).trans (van y hy)
  have dg' (y) (hy : C.p y = ↑b) (hr : C.e y = 2) :
      deriv (g.val ∘ C.s y) 0 = 0 := (dg y hy hr).trans (ram y hy hr)
  cases e : r i with
  | zero =>
    obtain ⟨y,hy⟩ := C.fiber_point b
    have eq : g.val = 0 := by
      let z : C.sec 0 := ⟨g.val,e ▸ g.property⟩
      exact funext fun x => (h0 z x y).trans (vg' y hy)
    have dep := lg.symm.trans (by rw [eq,map_zero])
    exact ni (Fintype.linearIndependent_iff.mp h.indep v dep i)
  | succ n =>
    let z : C.sec (n+1) := ⟨g.val,e ▸ g.property⟩
    obtain ⟨x,hx⟩ := C.divide b z vg' dg'
    have bound := h.bound x.property v ((C.lead_eq hx).trans lg) i ni
    omega

end Least
end Schubert.BHol.Cover
