module

public import ThreeGlobal.ExchangeLROppositeBlocks

/-!
# Every solution is contained in the sum of the opposite blocks

At each consecutive pair of rows the two relevant steps either span
the ambient space or are disjoint. In the latter case the lower rank
bounds inside the solution force it into their sum. Peeling off the
last row repeatedly turns these cuts into a covering by the blocks,
even when the blocks themselves overlap.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Duality

variable {K E V ι : Type} [Field K] [Field E] [AddCommGroup V] [Module E V]
    {n m k : ℕ} {a : ι → Fin k → ℕ} {i j : ι}

private theorem peel (F G : Fin k → Submodule E V) (up : Monotone F) (down : Antitone G)
    (r : Fin k) (x : V) (last : x ∈ F r)
    (first : ∀ u : Fin k, u.val = 0 → x ∈ G u)
    (cuts : ∀ u v : Fin k, u.val + 1 = v.val → v ≤ r → x ∈ F u ⊔ G v) :
    x ∈ ⨆ u, F u ⊓ G u := by
  induction h : r.val generalizing r x with
  | zero => exact (le_iSup (fun u => F u ⊓ G u) r) ⟨last,first r h⟩
  | succ l ih =>
    let u : Fin k := ⟨l,by omega⟩
    have e : u.val + 1 = r.val := h.symm
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (cuts u r e le_rfl)
    have h₁ : ∀ w : Fin k, w.val = 0 → y ∈ G w := by
      intro w hw
      exact (G w).add_mem_iff_left (down (by omega : w ≤ r) hz) |>.mp (first w hw)
    have h₂ : ∀ v w : Fin k, v.val+1 = w.val → w ≤ u → y ∈ F v ⊔ G w := by
      intro v w hv hw
      have wr : w ≤ r := by omega
      have mem : z ∈ F v ⊔ G w := Submodule.mem_sup_right (down wr hz)
      exact ((F v ⊔ G w).add_mem_iff_left mem).mp (cuts v w hv wr)
    have hz' : y + z ∈ F r ↔ z ∈ F r := (F r).add_mem_iff_right (up (show u ≤ r by omega) hy)
    exact Submodule.add_mem _ (ih u y hy h₁ h₂ rfl)
      ((le_iSup (fun u => F u ⊓ G u) r) ⟨hz'.mp last,hz⟩)

variable [Fintype ι]

omit [Fintype ι] in
private theorem cut (hij : i ≠ j)
    (P : ↥(solutions (geometricCell K ι n) a m)) (u v : Fin k)
    (stepEq : u.val + 1 = v.val) :
    P.val ≤ steps (geometricCell K ι n) a m i u ⊔ steps (geometricCell K ι n) a m j v.rev := by
  let g := geometricCell K ι n
  let A := steps g a m i u
  let B := steps g a m j v.rev
  by_cases h : prescribedPivots m (a i) u + prescribedPivots m (a j) v.rev ≤ n
  · have d : Disjoint (P.val ⊓ A) (P.val ⊓ B) :=
      (generic_disjoint K hij h).mono inf_le_right inf_le_right
    have e := Submodule.finrank_sup_add_finrank_inf_eq (P.val ⊓ A) (P.val ⊓ B)
    rw [disjoint_iff.mp d, finrank_bot] at e
    have left : u.val + 1 ≤ finrank (AlgebraicClosure (CellField K ι n)) ↥(P.val ⊓ A) := P.property.2 i u
    have right : v.rev.val + 1 ≤ finrank (AlgebraicClosure (CellField K ι n)) ↥(P.val ⊓ B) := P.property.2 j v.rev
    rw [Fin.val_rev] at right
    have eq : (P.val ⊓ A) ⊔ (P.val ⊓ B) = P.val :=
      Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
        (by rw [P.property.1]; omega)
    exact eq.symm.le.trans (sup_le_sup inf_le_right inf_le_right)
  have g' := generic_sup (n := n) K hij (prescribedPivots m (a i) u)
  exact le_trans le_top (g'.symm.le.trans (sup_le_sup le_rfl (flag_mono _ (by omega))))

omit [Fintype ι] in
private theorem endpoint {g : ι → Frame E (Fin n)}
    (P : ↥(solutions g a m)) (i : ι) {u : Fin k} (last : u.val + 1 = k) :
    P.val ≤ steps g a m i u := by
  have b := P.property.2 i u
  have e : P.val ⊓ steps g a m i u = P.val :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [P.property.1]; omega)
  exact e.symm.le.trans inf_le_right

theorem solution_le_blocks (s : Shape a n m) (hij : i ≠ j) (hk : 0 < k)
    (P : ↥(solutions (geometricCell K ι n) a m)) :
    P.val ≤ ⨆ r, block K n m a i j r := by
  let g := geometricCell K ι n
  let F := steps g a m i
  let G := fun r : Fin k => steps g a m j r.rev
  let r : Fin k := ⟨k-1,by omega⟩
  intro x hx
  refine peel F G (steps_mono g a s.rows s.bound i) (fun _ _ h => steps_mono g a s.rows s.bound j (Fin.rev_le_rev.mpr h))
    r x (endpoint P i (by dsimp [r]; omega) hx) ?_ ?_
  · exact fun u hu => endpoint P j (u := u.rev) (by rw [Fin.val_rev,hu]; omega) hx
  exact fun u v h _ => cut hij P u v h hx

end ThreePlane.Compute.Opposite
