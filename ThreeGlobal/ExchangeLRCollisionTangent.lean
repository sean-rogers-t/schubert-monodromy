module

public import ThreeGlobal.ExchangeLRCollisionPlanes

/-!
# First-order equations at a shared vector

For two varying quotient vectors, record both the determinant and
its first derivative. A nonzero middle vector suffices for transitivity
of the two vanishing statements together. This allows the fused problem
to control all first-order equations on its branch.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart.Collision

variable {ι : Type} {n a b : ℕ} {d : ι → ℕ} {f : Data n 0 (merged a b d)}
variable {p : Anchor n (Option (Option ι))} {u v : Point n (Option (Option ι))}

private def Along (x dx y dy : U) : Prop :=
  det x y = 0 ∧ det dx y + det x dy = 0

private theorem Along.rev {x dx y dy : U} (h : Along x dx y dy) : Along y dy x dx := by
  constructor
  · rw [swap_det,h.1,neg_zero]
  rw [swap_det dy,swap_det y,← neg_add,add_comm,h.2,neg_zero]

private theorem Along.trans {x dx y dy z dz : U} (h : Along y dy x dx)
    (g : Along y dy z dz) (hy : y ≠ 0) : Along x dx z dz := by
  refine ⟨det_trans hy h.1 g.1,?_⟩
  obtain ⟨r,rfl⟩ := collinear hy h.1
  obtain ⟨t,rfl⟩ := collinear hy g.1
  have a := h.2
  have b := g.2
  simp only [det,Pi.smul_apply,smul_eq_mul] at a b ⊢
  linear_combination r * b - t * a

private theorem Along.freeze {x dx y dy : U} {i : Fin 2}
    (h : Along x dx y dy) (hy : y ≠ 0) (hd : dy = 0)
    (hx : x ≠ 0) (m : x i = 1) (dm : dx i = 0) : dx = 0 := by
  have k := h.rev.2
  rw [hd,zero_det,zero_add] at k
  obtain ⟨r,e⟩ := collinear hx (det_trans hy h.rev.1 k)
  have t := congrFun e i
  rw [dm,Pi.smul_apply,smul_eq_mul,m,mul_one] at t
  rw [e,← t,zero_smul]

private theorem moving (s : Solved (special f) u) (k : Velocity p (special f) u v = 0)
    (i : Option (Option ι)) (j : Fin (pair (a+1) (b+1) d i + 1)) :
    Along (u.2 i) (v.2 i) (col u.1 (special f (.inr ⟨i,j⟩)))
      (col v.1 (special f (.inr ⟨i,j⟩))) :=
  ⟨s.2 i j,congrArg (fun t => t.2.2.2 i j) k⟩

private theorem moving_shared (s : Solved (special f) u) (k : Velocity p (special f) u v = 0)
    (z : col u.1 (shared f) ≠ 0) :
    Along (u.2 (some none)) (v.2 (some none)) (u.2 none) (v.2 none) :=
  (moving s k (some none) 0).rev.trans (moving s k none 0).rev z

private theorem fuse_velocity (r : Normal p u) (s : Solved (special f) u)
    (z : col u.1 (shared f) ≠ 0) (k : Velocity p (special f) u v = 0) :
    Velocity (fuseAnchor p) f (fusePoint u) (fusePoint v) = 0 := by
  have eq := moving_shared s k z
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have e := congrArg Prod.fst k
    exact e
  · exact funext fun i => congrArg (fun t => t.2.1 (retain i)) k
  · exact funext fun j => Fin.elim0 j
  funext i
  cases i with
  | some i => exact funext fun j => (moving s k (some (some i)) j).2
  | none =>
    have all : ∀ j, Along (u.2 none) (v.2 none) (col u.1 (f (.inr ⟨none,j⟩)))
        (col v.1 (f (.inr ⟨none,j⟩))) := by
      apply (fused_iff f (fun w => Along (u.2 none) (v.2 none) (col u.1 w) (col v.1 w))).mpr
      exact ⟨moving s k none 0,fun j => moving s k none j.succ,
        fun j => eq.trans (moving s k (some none) j.succ) (r.mark _)⟩
    exact funext fun j => (all j).2

variable [Fintype ι]

theorem rigid_of_shared_ne (h : Free f) (sq : Square n 0 (merged a b d))
    (r : Normal p u) (s : Solved (special f) u) (z : col u.1 (shared f) ≠ 0) :
    Rigid p (special f) u := by
  intro v k
  have e := h.rigid sq (fuse_normal r) (fuse_solved r s (agree s z))
    (fusePoint v) (fuse_velocity r s z k)
  have vanish (i : Option ι) : v.2 (retain i) = 0 := congrArg (fun t => t.2 i) e
  have matrix := congrArg Prod.fst e
  refine Prod.ext matrix ?_
  funext i
  rcases i with _ | (_|i)
  · exact vanish none
  · exact (moving_shared s k z).freeze (r.mark none) (vanish none)
      (r.mark (some none)) (r.2 (some none)) (congrArg (fun t => t.2.1 (some none)) k)
  exact vanish (some i)

/-- With zero shared image, a nonzero velocity of this image would
put both marks on the same line. This would give a fused solution
annihilating the shared vector. -/
private theorem shared_static (h : Free f) (sq : Square n 0 (merged a b d))
    (r : Normal p u) (s : Solved (special f) u) (z : col u.1 (shared f) = 0)
    (k : Velocity p (special f) u v = 0) : col v.1 (shared f) = 0 := by
  by_contra hd
  have left : det (col v.1 (shared f)) (u.2 none) +
      det (col u.1 (shared f)) (v.2 none) = 0 := (moving s k none 0).rev.2
  have right : det (col v.1 (shared f)) (u.2 (some none)) +
      det (col u.1 (shared f)) (v.2 (some none)) = 0 := (moving s k (some none) 0).rev.2
  rw [z,zero_det,add_zero] at left right
  have mergedSol := fuse_solved r s (det_trans hd right left)
  exact h.nonzero sq (fuse_normal r) mergedSol none 0 z

theorem rigid_of_shared_eq (h : Free f) (sq : Square n 0 (merged a b d))
    (st : Square n 1 (pair a b d)) (r : Normal p u) (s : Solved (special f) u)
    (z : col u.1 (shared f) = 0) : Rigid p (special f) u := by
  intro v k
  apply (shorter_free h).rigid st r (shorten_solved s z)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have e := congrArg Prod.fst k
    exact e
  · exact congrArg (fun t => t.2.1) k
  · exact funext fun _ => shared_static h sq r s z k
  funext i j
  rcases i with _ | (_|i)
  · exact (moving s k none j.succ).2
  · exact (moving s k (some none) j.succ).2
  exact (moving s k (some (some i)) j).2

end ThreePlane.Compute.LR.Chart.Collision
