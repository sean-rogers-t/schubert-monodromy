module

public import Schubert.ActiveImage

@[expose] public section

/-!
# Full support from the image of the active columns

Restricting a matrix to a collection of blocks means zeroing all other
columns. A nonzero relation supported on the retained blocks survives the
restriction. If the resulting image has codimension at most one, its kernel
is precisely that line of relations. Any omitted column would supply a
second, independent relation.
-/

open Module Matrix
namespace Schubert.FullSupport

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A supported kernel vector and a bound on the image of the retained
columns force every block to be retained, provided each block has a column. -/
theorem full_of_cut {J : Type*} [Fintype J]
    {M R : (J → K) →ₗ[K] (J → K)} {g : J → ι} {s : Finset ι} {x : J → K}
    (hg : Function.Surjective g)
    (cut : ∀ y, R y = M (fun j ↦ if g j ∈ s then y j else 0))
    (supported : ∀ j, x j ≠ 0 → g j ∈ s) (hx : x ≠ 0) (hright : M x = 0)
    (h : finrank K ((J → K) ⧸ LinearMap.range R) ≤ 1) :
    s = Finset.univ ∧ finrank K (LinearMap.ker M) = 1 := by
  classical
  have survives : x ∈ LinearMap.ker R := by
    have keep : (fun j ↦ if g j ∈ s then x j else 0) = x := by
      funext j
      by_cases hj : x j = 0
      · simp [hj]
      · simp [supported j hj]
    rw [LinearMap.mem_ker, cut, keep, hright]
  have nullity : finrank K (LinearMap.ker R) = 1 := by
    have pos : 1 ≤ finrank K (LinearMap.ker R) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro he
      rw [he, Submodule.mem_bot] at survives
      exact hx survives
    have rank := R.finrank_range_add_finrank_ker
    have quot := (LinearMap.range R).finrank_quotient_add_finrank
    omega
  have line := eq_span_singleton_of_mem_of_finrank_eq_one nullity survives hx
  have full : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨j, rfl⟩ := hg i
    by_contra hj
    have hxj : x j = 0 := Classical.byContradiction fun hn ↦ hj (supported j hn)
    have other : Pi.single j (1 : K) ∈ LinearMap.ker R := by
      have cleared : (fun l ↦ if g l ∈ s then (Pi.single j (1 : K) : J → K) l else 0) = 0 := by
        funext l
        by_cases hl : l = j
        · subst l
          simp [hj]
        · simp [Pi.single_eq_of_ne hl]
      rw [LinearMap.mem_ker, cut, cleared, map_zero]
    rw [line] at other
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp other
    have contradiction := congrFun hc j
    simp [hxj] at contradiction
  have restore : R = M := by
    apply LinearMap.ext
    intro y
    rw [cut, full]
    simp
  rw [restore] at nullity
  exact ⟨full, nullity⟩

/-- In each independent frame a nonzero column coefficient makes its entire
block active. Thus the bound on the active image forces full support and
a one-dimensional space of relations for the original frame matrix. -/
theorem full_and_nullity_one {α β : Type*} [Fintype α] [Fintype β]
    {v : ι → α → K} {g : α × β → ι} {b : α × β → β → K} {x : α × β → K}
    (hg : Function.Surjective g)
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j))
    (hx : x ≠ 0) (hright : Variation.frameMatrix (v ∘ g) b *ᵥ x = 0)
    (h : finrank K ((α × β → K) ⧸ LinearMap.range
        (ActiveImage.restricted v (Support.active (Blocks.grouped g b x)) g b)) ≤ 1) :
    Support.active (Blocks.grouped g b x) = Finset.univ ∧
      finrank K (LinearMap.ker (Variation.frameMatrix (v ∘ g) b).mulVecLin) = 1 := by
  refine full_of_cut (M := (Variation.frameMatrix (v ∘ g) b).mulVecLin) hg
    (ActiveImage.restricted_apply v _ g b) ?_ hx hright h
  intro j hj
  exact Support.mem_active.mpr ((Blocks.grouped_ne_zero_iff hb _).mpr ⟨j, rfl, hj⟩)

end Schubert.FullSupport
