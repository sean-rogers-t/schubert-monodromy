module

public import Schubert.StaircaseFactors

@[expose] public section

/-! # A rank-k deformation of every interlacing mask

Each summand becomes rank at most one after the prescribed column
rescaling. At parameter zero the exponent selects precisely its path.
The support hypothesis is only used to obtain smoothness and the
identity on the initial slice, not the rank bound.
-/

noncomputable section
namespace Schubert.Staircase
open Finset Filter Topology

variable {k m s : ℕ} {a : Fin s → ℕ} {C : Cells k m s} {X : Arr k m s}

namespace Track

variable (P : Track k m s)

def deformation (z : ℂ × Arr k m s) : Arr k m s :=
  fun i r => ∑ j, z.1 ^ P.exponent j i r * P.colScale j z.2 i * P.rowScale j z.2 r

theorem deformation_low (t : ℂ) (X : Arr k m s) :
    Low t (P.deformation (t,X)) := by
  let V (j : Fin k) (r : Fin (k+m)) := t ^ P.rowPower j r * P.rowScale j X r
  let U (i : Fin s) (j : Fin k) := t ^ P.columnPower j i * P.colScale j X i
  let L := Fintype.linearCombination ℂ V
  have bound : Module.finrank ℂ (LinearMap.range L) ≤ k := by
    simpa using L.finrank_range_le
  refine le_trans (Submodule.finrank_mono ?_) bound
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨U i,?_⟩
  funext r
  simp only [L,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    U,V,sX,deformation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [← mul_assoc,← mul_assoc,← pow_add,P.power_eq,pow_add]
  ring

theorem deformation_start (h : P.Live X) : P.deformation (0,X) = mask P.cells X := by
  funext i r
  have vanish (j : Fin k) (hj : r ∉ P.run i j) :
      (0:ℂ) ^ P.exponent j i r * P.colScale j X i * P.rowScale j X r = 0 := by
    rw [zero_pow ((P.on_run j i r).not.mpr hj),zero_mul,zero_mul]
  simp only [deformation,mask]
  split
  · rename_i hr
    obtain ⟨j,_,hjr⟩ := mem_biUnion.mp hr
    rw [sum_eq_single_of_mem j (mem_univ j), (P.on_run j i r).mpr hjr,pow_zero,one_mul,
      P.factor j h hjr]
    exact fun l _ ne => vanish l fun mem => Finset.disjoint_left.mp
      ((P.disjoint i) (mem_univ l) (mem_univ j) ne) mem hjr
  · rename_i hr
    exact sum_eq_zero (fun j _ => vanish j (fun hx => hr (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)))

private theorem slot_cont (X : Arr k m s) (i : Fin s) (r : Fin (k+m)) :
    ContDiffAt ℂ 1 (fun Y : Arr k m s => Y i r) X :=
  (contDiffAt_apply ℂ (fun _ => ℂ) r (X i)).comp X
    (contDiffAt_apply ℂ (fun _ => Fin (k+m) → ℂ) i X)

theorem live_near (h : P.Live X) : ∀ᶠ Y in 𝓝 X, P.Live Y := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun r => ?_
  by_cases hr : r ∈ P.cells i
  · exact ((slot_cont X i r).continuousAt.eventually_ne (h i r hr)).mono fun _ h' _ => h'
  · exact Eventually.of_forall fun _ hin => (hr hin).elim

theorem edge_cont (h : P.Live X) (j : Fin k) (t : Fin s) :
    ContDiffAt ℂ 1 (fun Y => P.edge j Y t) X := by
  by_cases ht : t.val+1 < s
  · simp only [edge,dite_eq_left ht]
    exact (slot_cont X _ _).div (slot_cont X _ _)
      (P.live_on j h t (P.node t.succ j) (mem_Icc.mpr ⟨P.step _ _,le_rfl⟩))
  · simp only [edge,dite_eq_right ht]
    exact contDiffAt_const

theorem col_cont (h : P.Live X) (j : Fin k) (i : Fin s) :
    ContDiffAt ℂ 1 (fun Y => P.colScale j Y i) X :=
  contDiffAt_prod (f:=fun t Y => P.edge j Y t) (fun t _ => P.edge_cont h j t)

theorem row_cont (h : P.Live X) (j : Fin k) (r : Fin (k+m)) :
    ContDiffAt ℂ 1 (fun Y => P.rowScale j Y r) X := by
  by_cases v : ∃ i, r ∈ P.run i j
  · simp only [rowScale,dite_eq_left v]
    exact (slot_cont X _ _).div (P.col_cont h j _) (P.col_ne j h _)
  · simp only [rowScale,dite_eq_right v]
    exact contDiffAt_const

theorem deformation_cont (h : P.Live X) : ContDiffAt ℂ 1 P.deformation (0,X) := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro r
  apply ContDiffAt.sum
  intro j _
  exact ((contDiffAt_fst.pow (P.exponent j i r)).mul
    ((P.col_cont h j i).comp (0,X) contDiffAt_snd)).mul
    ((P.row_cont h j r).comp (0,X) contDiffAt_snd)

end Track

/-- Every admissible antidiagonal-free support has a smooth lift whose
rescaled columns satisfy the entire rank bound, including all minors. -/
theorem Valid.lift (h : Valid a C) (total : ∑ i, a i = k*m)
    (hx : ∀ i r, X i r ≠ 0 ↔ r ∈ C i) : Nonempty (Lift C X) := by
  let P := profile C
  have live : P.Live X := fun i r hr => (hx i r).mpr ((h.saturated total).1 ▸ hr)
  refine ⟨P.deformation,P.deformation_cont live,?_,fun t _ => P.deformation_low t⟩
  filter_upwards [P.live_near live] with Y hY
  rw [P.deformation_start hY,show P.cells = C from (h.saturated total).1]

end Schubert.Staircase
