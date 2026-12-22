module

public import Schubert.StaircaseMinors
public import Schubert.StaircaseLift
public import Schubert.StaircaseEquiv

@[expose] public section

/-!
# Normalized minor equations near a saturated limiting support

A missing entry sits on a forbidden antidiagonal together with k
supported entries. The product of those entries is a unit nearby.
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


theorem forbidden (h : Valid a C) (total : ∑ i, a i = k*m)
    (i : Fin s) (r : Fin (k+m)) (hr : r ∉ C i) :
    ∃ (x : Fin (k+1) → Fin s) (y : Fin (k+1) → Fin (k+m)) (j : Fin (k+1)),
    StrictMono x ∧ StrictAnti y ∧ x j = i ∧ y j = r ∧ ∀ l, l ≠ j → y l ∈ C (x l) := by
  obtain ⟨x,y,hx,hy,hm⟩ := h.maximal total i r hr
  have ex : ∃ j, y j ∉ C (x j) := by
    by_contra! no
    exact h.2 ⟨x,y,hx,hy,no⟩
  obtain ⟨j,hj⟩ := ex
  have xj : x j = i := by
    by_contra ne
    exact hj (by simpa [Function.update_of_ne ne] using hm j)
  have yj : y j = r := (Finset.mem_insert.mp (by simpa [xj] using hm j)).resolve_right
    (by simpa [xj] using hj)
  refine ⟨x,y,j,hx,hy,xj,yj,fun l ne => ?_⟩
  have xl : x l ≠ i := xj ▸ hx.injective.ne ne
  simpa [Function.update_of_ne xl] using hm l

theorem slot (h : Valid a C) (total : ∑ i, a i = k*m)
    (S : Slice K L C) (i : Fin s) (r : Fin (k+m)) :
    ∃ g : ℂ × Arr k m s → ℂ,
      ContDiffAt ℂ 1 g (0,S.center) ∧
      (∀ᶠ Y in 𝓝 S.center, g (0,Y) = Y i r - mask C Y i r) ∧
      ∀ t : ℂ, t ≠ 0 → ∀ Y, Low t Y → g (t,Y) = 0 := by
  by_cases hr : r ∈ C i
  · exact ⟨fun _ => 0,contDiffAt_const,Eventually.of_forall fun Y => by
      simp [mask,hr],fun _ _ _ _ => rfl⟩
  obtain ⟨x,y,j,hx,hy,xj,yj,others⟩ := forbidden h total i r hr
  let d := fun Y : Arr k m s => ∏ l ∈ univ.erase j, Y (x l) (y l)
  have cd : ContDiff ℂ 1 d := contDiff_prod fun l _ =>
    (contDiff_apply ℂ _ (y l)).comp (contDiff_apply ℂ _ (x l))
  have nd : d S.center ≠ 0 := prod_ne_zero_iff.mpr fun l hl =>
    (S.support _ _).mpr (others l (mem_erase.mp hl).1)
  refine ⟨fun p => minor x y p / d p.2,
    smooth_minor.contDiffAt.div (cd.comp contDiff_snd).contDiffAt nd,?_,?_⟩
  · filter_upwards [cd.continuous.continuousAt.eventually_ne nd] with Y n
    rw [minor_start hx hy, ← prod_erase_mul _ _ (mem_univ j),xj,yj]
    simp [mask,hr]
    exact mul_div_cancel_left₀ _ n
  · intro t nt Y lo
    exact (congrArg (· / d Y) (minor_zero hx hy nt lo)).trans (zero_div _)

end Schubert.Staircase
