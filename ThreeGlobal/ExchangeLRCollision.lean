module

public import ThreeGlobal.ExchangeLRCollisionTangent

/-!
# Regularity of the entire special configuration

The generic fused and shorter problems jointly control every solution
when the two tests share their first vector. Even on the branch where
that vector vanishes, every marked block still has a nonzero image.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart.Collision

variable {ι : Type} [Fintype ι] {n a b : ℕ} {d : ι → ℕ}
  {f : Data n 0 (merged a b d)}
  {p : Anchor n (Option (Option ι))} {u : Point n (Option (Option ι))}

/-- First-order rigidity and unique determination of every marked line. -/
theorem regular (h : Free f) (sq : Square n 0 (merged a b d))
    (st : Square n 1 (pair a b d)) (r : Normal p u) (s : Solved (special f) u) :
    Rigid p (special f) u ∧ Live (special f) u := by
  by_cases z : col u.1 (shared f) = 0
  · refine ⟨rigid_of_shared_eq h sq st r s z,?_⟩
    have nz := (shorter_free h).nonzero st r (shorten_solved s z)
    rintro (_|(_|i))
    · exact ⟨(0 : Fin (a+1)).succ,nz none 0⟩
    · exact ⟨(0 : Fin (b+1)).succ,nz (some none) 0⟩
    exact ⟨0,nz (some (some i)) 0⟩
  refine ⟨rigid_of_shared_ne h sq r s z,?_⟩
  rintro (_|(_|i))
  · exact ⟨0,z⟩
  · exact ⟨0,z⟩
  exact ⟨0,h.nonzero sq (fuse_normal r) (fuse_solved r s (agree s z)) (some i) 0⟩

end ThreePlane.Compute.LR.Chart.Collision
