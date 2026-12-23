module

public import ThreePlane.Generic
public import ThreePlane.ExactRows

/-!
# An exact noncritical witness over the reference field

The given transverse solution already has the prescribed intersection ranks,
even over a finite field. No change of flags or base field is required.
-/

@[expose] public section

namespace ThreePlane.Frame

open Module

variable {F ι : Type*} [Field F] [Fintype ι] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {g : ι → Frame F (Fin n)} {H : Submodule F (Fin n → F)}

/-- For a fixed framed solution, joint transversality is equivalent to
attaining all prescribed ranks and having no critical tangent. -/
theorem Solution.transverse_iff_exact_noncritical (h : Solution g a m H) (p : Shape a n m) :
    JointTransverse H (steps g a m) ↔
      (∀ i j, finrank F ↥(H ⊓ steps g a m i j) = j.val + 1) ∧
        ¬ Critical H (steps g a m) := by
  have hn : finrank F (Fin n → F) = k + m := by simp [p.size]
  constructor
  · intro ht
    exact ht.exact_noncritical hn h.1 h.2 p.bound
      (fun i j ↦ (steps_dim g a p.size i j).le) p.area
  · rintro ⟨hr, hc⟩
    have hs := finrank_joint_add_km p.bound hn h.1
      (steps_mono g a p.rows p.bound) (steps_dim g a p.size) hr p.area
    exact (jointTransverse_iff_not_critical (expected_of_size hn h.1 hs)).mpr hc

/-- Extract an exact noncritical reference solution from positivity. -/
theorem Positive.exact (w : Positive F a n m) (p : Shape a n m) :
    ∃ (g' : ι → Frame F (Fin n)) (H' : Submodule F (Fin n → F)),
      Solution g' a m H' ∧
      (∀ i j, finrank F ↥(H' ⊓ steps g' a m i j) = j.val + 1) ∧
      ¬ Critical H' (steps g' a m) := by
  obtain ⟨g', H', h, ht⟩ := w
  exact ⟨g', H', h, (h.transverse_iff_exact_noncritical p).mp ht⟩

/-- Either witness formulation can be used for a square shape. -/
theorem positive_iff_exact_noncritical (p : Shape a n m) :
    Positive F a n m ↔
      ∃ (g' : ι → Frame F (Fin n)) (H' : Submodule F (Fin n → F)),
        Solution g' a m H' ∧
        (∀ i j, finrank F ↥(H' ⊓ steps g' a m i j) = j.val + 1) ∧
        ¬ Critical H' (steps g' a m) := by
  refine ⟨fun w ↦ w.exact p, ?_⟩
  rintro ⟨g', H', h, he⟩
  exact ⟨g', H', h, (h.transverse_iff_exact_noncritical p).mpr he⟩

end ThreePlane.Frame
