module

public import Schubert.BDiffIntrinsic
public import Schubert.BDiffHol
public import Schubert.BDiffRegularEquiv
public import Schubert.BHolGrowth

@[expose] public section

/-!
# The analytic geometric genus as a vector-space dimension

Use a least-height basis, its squared determinant, and trace duality.
The proof of the dimension statement does not use the topological
Euler calculation, algebraic Riemann–Roch, or a conjectural bridge to
sheaf cohomology.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology Module PenFlag OneInput BGen BVal BForm BCut

namespace Cover

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {d : ℕ} (C : Cover Y d)

/-- Independent analytic Riemann–Hurwitz via trace pairing and discriminant.
Here omega is the representation by meromorphic coefficients relative to dp,
with analytic extension required in the normalized local parameters. -/
theorem trace_hurwitz (ha : C.Ample) :
    FiniteDimensional ℂ C.omega ∧ C.D.ncard + 2 = 2 * (d + finrank ℂ C.omega) := by
  obtain ⟨r,f,l⟩ := C.least_exists ha
  let : ∀ i, FiniteDimensional ℂ (poly (r i)) := fun i => poly_finite _
  obtain ⟨L⟩ := l.trace_equiv
  have hd := C.disc r f l.mem l.indep l.jets
  have hr := l.poly_dim
  refine ⟨FiniteDimensional.of_surjective L.toLinearMap L.surjective,?_⟩
  rw [← L.finrank_eq]
  omega

end Cover

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

/-- Geometric genus of the unmarked curve over ℂ. Every normalized
immersed graph atlas has the indicated space of holomorphic one-forms. -/
def HasGenus (P : Flag ℂ α β a i) (γ : ℕ) : Prop :=
  Nonempty (Frames P) ∧ ∀ A : Frames P, FiniteDimensional ℂ (Hol A) ∧ finrank ℂ (Hol A) = γ

omit [Fintype ι] in
theorem HasGenus.unique {γ γ' : ℕ} (h : HasGenus P γ) (h' : HasGenus P γ') : γ = γ' := by
  obtain ⟨A⟩ := h.1
  exact (h.2 A).2.symm.trans (h'.2 A).2

def HasGrowth (P : Flag ℂ α β a i) (d γ : ℕ) : Prop :=
  ∃ (C : Cover (Total P) d) (A : Frames P), Model P C ∧
    (∀ y, (A y).e.symm =ᶠ[𝓝 0] C.s y) ∧ C.Hilbert γ

/-- The genus here is computed as a dimension before it is related to
the number of branch values. -/
theorem analytic_hurwitz (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (hm : 0 < Fintype.card β) (cuts : Cuts P) (sm : Smooth P) :
    ∃ γ : ℕ, HasGenus P γ ∧ HasGrowth P d γ ∧
      (branchValues P).ncard + 2 = 2 * (d + γ) := by
  obtain ⟨C,A,M,amp,same⟩ := ample_model H pos cap total hm cuts sm
  let := H.compact
  let := H.pathConnected
  obtain ⟨fin,hr⟩ := C.trace_hurwitz amp
  obtain ⟨L⟩ := C.hol_equiv A same
  refine ⟨finrank ℂ C.omega,⟨⟨A⟩,fun B => ?_⟩,⟨C,A,M,same,C.hilbert amp hr⟩,
    by rwa [← M.branching]⟩
  obtain ⟨T⟩ := hol_change B A
  let e := T.trans L
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,e.finrank_eq⟩

end Schubert.BHol
