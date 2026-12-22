module

public import Schubert.BDiffBranchLocal
public import Schubert.BDiffRegularMatrix
public import Schubert.BHolDiscBranch

@[expose] public section

/-! # Trace in the invertible jet matrix at a branch value

Replacing one colliding row by a divided difference changes the two
unknowns on that pair. The identity below is pointwise, before taking
limits or assuming any regularity of the unknowns.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology
open scoped Classical OnePoint
variable {d : ℕ}

/-- The coefficient change dual to replacing row i by (row i - row k)/s. -/
def jetCoeffs (i k : Fin d) (s : ℂ) (v : Fin d → ℂ) (l : Fin d) : ℂ :=
  if l = i then s * v i else if l = k then v k + v i else v l

theorem trace_factor {M : Mat d} {i k : Fin d} (ne : k ≠ i) {s : ℂ} {u : Fin d → ℂ}
    (eq : M i = M k + s • u) (v : Fin d → ℂ) (j : Fin d) :
    ∑ l, M l j * v l = ∑ l, M.updateRow i u l j * jetCoeffs i k s v l := by
  let a := M k j * v i
  have point (l : Fin d) : M.updateRow i u l j * jetCoeffs i k s v l =
      M l j * v l + (if l = k then a else 0) - (if l = i then a else 0) := by
    by_cases li : l = i
    · subst l
      simp only [Matrix.updateRow_self,jetCoeffs,ite_true,ite_eq_right ne.symm,eq,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,a]
      ring
    by_cases lk : l = k
    · subst l
      simp only [Matrix.updateRow_ne ne,jetCoeffs,ite_eq_right ne,ite_true,a]
      ring
    rw [Matrix.updateRow_ne li]
    simp [jetCoeffs,li,lk]
  simp_rw [point]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

namespace Cover
variable {Y : Type} [TopologicalSpace Y] (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ} {F : Y → ℂ} {B : Fin d → ℂ → ℂ} {b : ℂ}

def branch_unknown (F : Y → ℂ) (x : C.Fiber b) (e : Fin d ≃ Option (C.Fiber b))
    (l : Fin d) (s : ℂ) :=
  jetCoeffs (e.symm none) (e.symm (some x)) s (F ∘ C.branch_label x s ∘ e) l

theorem unknown_minus (F : Y → ℂ) (x : C.Fiber b) (e : Fin d ≃ Option (C.Fiber b)) :
    C.branch_unknown F x e (e.symm none) = fun s => s * F (C.s x.val (-s)) := by
  funext s
  simp [branch_unknown,jetCoeffs,branch_label]

theorem unknown_plus (F : Y → ℂ) (x : C.Fiber b) (e : Fin d ≃ Option (C.Fiber b)) :
    C.branch_unknown F x e (e.symm (some x)) =
      fun s => F (C.s x.val s) + F (C.s x.val (-s)) := by
  funext s
  simp [branch_unknown,jetCoeffs,branch_label]

theorem unknown_other (F : Y → ℂ) (x : C.Fiber b) (e : Fin d ≃ Option (C.Fiber b))
    (y : C.Fiber b) (ne : y ≠ x) :
    C.branch_unknown F x e (e.symm (some y)) = fun s => F (C.s y.val (s^2)) := by
  funext s
  simp [branch_unknown,jetCoeffs,branch_label,ne]

theorem branch_system [T2Space Y] (h : C.Trace f F B)
    (x : C.Fiber b) (hx : C.e x.val = 2) (e : Fin d ≃ Option (C.Fiber b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ j,
      B j (b+s^2) = ∑ l, C.jetMat f x e s l j * C.branch_unknown F x e l s := by
  filter_upwards [C.branch_labels x hx e] with s hs j
  rw [h _ _ hs j]
  exact trace_factor (e.symm.injective.ne (by simp)) (C.jetMat_row f x e s)
    (F ∘ C.branch_label x s ∘ e) j

theorem branch_matrix_iff [T2Space Y] (hf : ∀ j, f j ∈ C.sec (r j))
    (hj : C.JetIndependent f) (h : C.Trace f F B)
    (x : C.Fiber b) (hx : C.e x.val = 2) (e : Fin d ≃ Option (C.Fiber b)) :
    (∀ j, Extends (fun s => B j (b+s^2))) ↔ ∀ l, Extends (C.branch_unknown F x e l) :=
  extends_sum_iff (M := C.jetMat f x e) (C.jetMat_an hf x e)
    (C.jetMat_det hj x hx e) (C.branch_system h x hx e)

end Cover
end Schubert.BHol
