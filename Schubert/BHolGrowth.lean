module

public import Schubert.BHolCharts
public import Schubert.BHolDisc
public import Schubert.BDiffPoly

@[expose] public section

/-!
# Dimensions of functions with poles in an ordinary fiber

For the minimum-height basis, d−1 heights are positive. Their sum is
half the branch count. The exact dimension at every height gives the
Hilbert formula, with no unknown threshold.
-/

noncomputable section
namespace Schubert.BHol
open Set Filter Topology Module Intrinsic PenFlag OneInput BGen BCut
open scoped Classical OnePoint

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- The pole-space dimension function, including the constant term. -/
def Hilbert (γ : ℕ) : Prop :=
  (∀ n, FiniteDimensional ℂ (C.sec n)) ∧
  (∀ n ≥ γ, finrank ℂ (C.sec n) + γ = d*n+1) ∧
  ∃ r : Fin d → ℕ, (∑ j, r j) + 1 = d+γ ∧
    (∑ j, (r j - 1)) = γ ∧ (∀ j, r j ≤ γ+1) ∧
    ∀ n, finrank ℂ (C.sec n) = ∑ j, (n+1-r j)

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]

omit [T2Space Y] in
theorem Least.gaps {C : Cover Y d} {r : Fin d → ℕ} {f : Fin d → Y → ℂ} (l : C.Least r f) :
    (∑ j, (r j - 1)) + d = (∑ j, r j) + 1 := by
  let : ∀ i, FiniteDimensional ℂ (poly (r i)) := fun i => poly_finite _
  have h := l.poly_dim
  rw [finrank_pi_fintype] at h
  simpa only [BHol.poly_dim] using h

theorem hilbert (ha : C.Ample) {γ : ℕ} (hr : C.D.ncard + 2 = 2 * (d+γ)) :
    C.Hilbert γ := by
  obtain ⟨r,f,l⟩ := C.least_exists ha
  have hd := C.disc r f l.mem l.indep l.jets
  have hs : (∑ j, r j) + 1 = d+γ := by omega
  have hg : (∑ j, (r j - 1)) = γ := by have := l.gaps; omega
  have bound (j) : r j ≤ γ + 1 := by
    have := Finset.single_le_sum (f:=fun j => r j - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  refine ⟨C.sec_finite,?_,r,hs,hg,bound,l.dimension⟩
  intro n hn
  have eq : finrank ℂ (C.sec n) + ∑ j, r j = d * (n+1) := by
    rw [l.dimension,← Finset.sum_add_distrib]
    simp_rw [fun j => Nat.sub_add_cancel (show r j ≤ n+1 from
      (bound j).trans (Nat.add_le_add_right hn 1))]
    simp
  rw [Nat.mul_add,Nat.mul_one] at eq
  omega

end Cover

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

/-- A single coordinate and an actual graph atlas simultaneously realize
the covering, jet and leading-term constructions. -/
theorem ample_model (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (hm : 0 < Fintype.card β) (cut : Cuts P) (sm : Smooth P) :
    ∃ (C : Cover (Total P) d) (A : BForm.Frames P), Model P C ∧ C.Ample ∧
      ∀ y, (A y).e.symm =ᶠ[𝓝 0] C.s y := by
  obtain ⟨S⟩ := sections pos cap hm cut
  obtain ⟨C,M,avoid⟩ := model H cap total _ S.finite
  have clean : Clean P := ⟨cut.avoids,cut.lines⟩
  obtain ⟨A,hA⟩ := M.atlas pos cap total clean sm
  exact ⟨C,A,M,model_ample pos cap total hm clean sm M S avoid,hA⟩

end Schubert.BHol
