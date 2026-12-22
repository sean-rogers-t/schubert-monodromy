module

public import Schubert.BDiffBranchMatrix

@[expose] public section

/-! # Holomorphic differentials detected by traces at a simple branch value

Over a double point one factor of the coordinate absorbs a possible
simple pole of the coefficient relative to the base differential.
The other points of the same fiber require no factor at all.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ} {F : Y → ℂ} {B : Fin d → ℂ → ℂ} {b : ℂ}

theorem branch_unknown_iff (x : C.Fiber b) (hx : C.e x.val = 2)
    (e : Fin d ≃ Option (C.Fiber b)) :
    (∀ l, Extends (C.branch_unknown F x e l)) ↔
    ∀ y, C.p y = ↑b → Extends (fun t => t^(C.e y - 1) * F (C.s y t)) := by
  have px : C.p x.val = ↑b := x.property
  have other (y : C.Fiber b) (ne : y ≠ x) : C.e y.val = 1 := by
    have py : C.p y.val = ↑b := y.property
    exact (C.degree _).resolve_right
      (fun h => ne (Subtype.ext (C.unique _ _ (py.trans px.symm) h hx)))
  constructor
  · intro hu y py
    let z : C.Fiber b := ⟨y,py⟩
    by_cases eq : z = x
    · have he : y = x.val := congrArg Subtype.val eq
      have hn := hu (e.symm none)
      rw [C.unknown_minus] at hn
      rw [he,hx]
      simp only [Nat.reduceSub,pow_one]
      exact (extends_reflect_iff (F := F ∘ C.s x.val)).mp hn
    have hn := hu (e.symm (some z))
    rw [C.unknown_other _ _ _ _ eq] at hn
    rw [show C.e y = 1 from other z eq]
    simp only [Nat.sub_self,pow_zero,one_mul]
    exact extends_square_iff.mp hn
  intro hu l
  have h := hu x.val px
  simp only [hx,Nat.reduceSub,pow_one] at h
  obtain ⟨i,rfl⟩ := e.symm.surjective l
  cases i with
  | none =>
    rw [C.unknown_minus]
    exact extends_reflect (F := F ∘ C.s x.val) h
  | some y =>
    by_cases eq : y = x
    · subst y
      rw [C.unknown_plus]
      exact extends_pair (F := F ∘ C.s x.val) h
    have hy := hu y.val y.property
    simp only [other y eq,Nat.sub_self,pow_zero,one_mul] at hy
    rw [C.unknown_other _ _ _ _ eq]
    exact extends_square_iff.mpr hy

/-- Trace regularity is equivalent to the differential extension condition
at every point over a branch value, including its ordinary companions. -/
theorem trace_branch [T2Space Y] (hf : ∀ j, f j ∈ C.sec (r j))
    (hj : C.JetIndependent f) (h : C.Trace f F B) (b : ℂ) (hb : b ∈ C.D) :
    (∀ j, Extends (fun t => B j (b+t))) ↔
      ∀ y, C.p y = ↑b → Extends (fun t => t^(C.e y - 1) * F (C.s y t)) := by
  obtain ⟨y,py,hy⟩ := (C.bad b).mp hb
  let x : C.Fiber b := ⟨y,py⟩
  obtain ⟨e⟩ := C.branch_equiv hb
  rw [← C.branch_unknown_iff x hy e,← C.branch_matrix_iff hf hj h x hy e]
  exact forall_congr' (fun j => (extends_square_iff (f := fun t => B j (b+t))).symm)

end Schubert.BHol.Cover
