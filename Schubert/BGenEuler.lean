module

public import Schubert.BGenCover
public import Schubert.BCellLift
public import Schubert.BCellCW
public import Schubert.BValParity

@[expose] public section

/-!
# Euler characteristic and topological Riemann–Hurwitz for simple covers

We construct a Mathlib CW structure on the given total space. The alternating
sum runs over every dimension. The existence of a nonnegative integral genus
also follows directly from the sheet matchings, independently of any
algebraic branch formula.
-/

noncomputable section
namespace Schubert.BGen
open Set Topology BCell BVal OneInput PenFlag

/-- Euler characteristic witnessed by a finite Mathlib CW structure.
The proposition includes the vanishing of cells above dimension two. -/
def HasEuler (Y : Type) [TopologicalSpace Y] (χ : ℤ) : Prop :=
  ∃ _w : CWComplex (univ : Set Y),
    CWComplex.Finite (univ : Set Y) ∧
    (∀ n : ℕ, 2 < n → IsEmpty (_root_.Topology.CWComplex.cell (univ : Set Y) n)) ∧
    (∑ᶠ n : ℕ, (-1 : ℤ)^n *
      Nat.card (_root_.Topology.CWComplex.cell (univ : Set Y) n)) = χ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} {D : Set X} {d : ℕ}

theorem hasEuler_cells {V E F : Type} [Finite V] [Finite E] [Finite F]
    (C : Cells Y V E F) :
    HasEuler Y ((Nat.card V : ℤ) - Nat.card E + Nat.card F) := by
  let := C.cw
  refine ⟨C.cw,C.finite_cw,C.high_cw,?_⟩
  refine (finsum_eq_sum_of_support_subset _ ?_).trans C.euler_cw
  intro n hn
  by_contra hs
  have high : 2 < n := by
    change n ∉ Finset.range 3 at hs
    rw [Finset.mem_range] at hs
    omega
  have := C.high_cw n high
  exact (Function.mem_support.mp hn) (by simp)

namespace SphereCover
variable [T2Space X] [T2Space Y] [CompactSpace Y] (H : SphereCover p D d)
include H

theorem euler : HasEuler Y (2 * (d : ℤ) - D.ncard) := by
  obtain ⟨T,C,sub,_⟩ := H.cells
  obtain ⟨V,E,F,fv,fe,ff,L,eq⟩ :=
    lift_hemispheres H.cont H.fin H.op H.cov H.size H.loss H.finite C sub
  rw [← eq]
  exact hasEuler_cells L

theorem even (ramified : ∀ b ∈ D, ∃ z, p z = b ∧ IndexTwo p z) : Even D.ncard := by
  obtain ⟨T,C,sub,B⟩ := H.cells
  obtain ⟨A,L⟩ := H.labels C sub
  exact parity B L C.face_cont H.finite H.loss ramified

/-- This version of Riemann–Hurwitz needs neither a count by intersection
theory nor the algebraic Riemann–Hurwitz theorem. -/
theorem hurwitz (ramified : ∀ b ∈ D, ∃ z, p z = b ∧ IndexTwo p z) :
    ∃! g : ℕ, HasEuler Y (2 - 2 * (g : ℤ)) ∧ D.ncard + 2 = 2 * (d + g) := by
  obtain ⟨m,hm⟩ := H.even ramified
  have low := H.lower
  have h : 2 * (d : ℤ) - D.ncard = 2 - 2 * ((m + 1 - d : ℕ) : ℤ) := by omega
  exact ⟨m+1-d,⟨h ▸ H.euler, by omega⟩,fun g hg => by omega⟩

end SphereCover

/-- Holds even on a pencil for which auxiliary cuts were not supplied. -/
theorem pencil_hurwitz {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} {P : Flag ℂ α β a i} (H : PencilTheorem P d) :
    ∃! g : ℕ, HasEuler (Total P) (2 - 2 * (g : ℤ)) ∧
      (branchValues P).ncard + 2 = 2 * (d + g) := by
  let := H.compact
  apply (sphere_cover H).hurwitz
  intro b hb
  obtain ⟨z,hz,two,_⟩ := (H.simple b hb).2.2.2.1
  exact ⟨z,hz,two⟩

end Schubert.BGen
