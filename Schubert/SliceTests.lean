module

public import Schubert.NormalizedSlots
public import Schubert.GenericFiber

@[expose] public section

/-!
# The two estimates on normalized coordinates

Rescaling a mark and changing a row basis preserve both normal maps.
With the marks fixed, the row correction vanishes on the kernel of each
equation block. This proves the same tests with no frame variables left.
-/

namespace Schubert.Slice
open Module Stacked Normal Derivative Framed Gauge Infinitesimal Support

variable {k K α β ι δ : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {p : ι → α} {q : ∀ i, Fin (Fintype.card β - a i) → β}

theorem tests (norm : Normalized v N p q)
    (prime : GenericDivisor k (coords v N extra p q)) (s : Finset ι) :
    Motion.Tests k v s (stack N s) := by
  obtain ⟨L,hL⟩ := motions norm prime s
  constructor
  · apply two_blocks _ _ L
    intro d hd
    obtain ⟨D,hv,hn⟩ := hL d hd
    rw [← markFix_normal v p s d.1, ← rowFix_normal N q s d.2]
    exact ⟨hv.zero_normal,hn.zero_normal⟩
  · refine ⟨L.comp (LinearMap.inr _ _ _), fun C hc => ?_⟩
    obtain ⟨D,hv,hn⟩ := hL (0,C) hc
    change Entries D (marks v s) (markFix v p s 0) at hv
    rw [map_zero] at hv
    refine ⟨D,hv,fun i x hx j => ?_⟩
    have h := hn.product_rule x ⟨i,j⟩
    change D (stack N s x ⟨i,j⟩) = rowFix N q s C x ⟨i,j⟩ + _ at h
    have hx0 : N i x = 0 := funext hx
    rw [hx, map_zero, rowFix_kernel N q s C i x hx0 j] at h
    exact h.symm

/-- Both geometric estimates at the generic point of an actual prime
divisor in the normalized coordinate space, for any support. -/
theorem divisorBounds [Fintype ι] (norm : Normalized v N p q)
    (prime : GenericDivisor k (coords v N extra p q)) (u : ι → β → K) :
    DivisorBounds (fun i => LinearMap.ker (N i)) a v u (Fintype.card β) := by
  apply bounds_of_defect (tests norm prime (active u)).joint
  intro i x
  rw [LinearMap.mem_ker]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

omit [Fintype α] [DecidableEq ι] in
/-- A nonzero element of the kernel has a nonzero entry outside the
identity pivot columns. This includes blocks with no equations. -/
theorem nonpivot (norm : Normalized v N p q) (i : ι)
    (w : β → K) (hw : w ≠ 0) (hk : N i w = 0) :
    ∃ r, (∀ j, r ≠ q i j) ∧ w r ≠ 0 := by
  classical
  by_contra! no
  let z := fun j => w (q i j)
  have express : w = ∑ j, z j • Pi.single (q i j) 1 := by
    funext r
    rw [Finset.sum_apply]
    by_cases hr : ∃ j, r = q i j
    · obtain ⟨j,rfl⟩ := hr
      simp [Pi.single_apply, (norm.injective i).eq_iff, z]
    · push Not at hr
      rw [no r hr]
      exact (Finset.sum_eq_zero fun j _ => by
        simp [Pi.single_eq_of_ne (hr j)]).symm
  have zz : z = 0 := by
    funext l
    have he := congrFun hk l
    rw [express, map_sum] at he
    simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, norm.rows, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using he
  exact hw (by simpa [zz] using express)

end Schubert.Slice
