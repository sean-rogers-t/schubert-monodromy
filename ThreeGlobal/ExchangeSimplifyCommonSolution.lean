module

public import ThreeGlobal.ExchangeSimplifyBalance

/-!
# Deletion of selected rows as an equivalence of solution sets

Every retained inequality projects to the corresponding inequality for
the shortened partition. The deleted inequality follows from its
predecessor and the one newly added dimension in the pullback.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame Module Submodule

variable {L ι : Type} [Field L] [Fintype ι] {n k m : ℕ}
  {a : ι → Fin (k+1) → ℕ} {r : ι → Fin (k+1)}
  {g : ι → Frame L (Fin (n+1))} {h : ι → Frame L (Fin n)}
  {q : (Fin (n+1) → L) →ₗ[L] (Fin n → L)}

omit [Fintype ι] in
theorem Quotient.pull_rank {p : ι → Fin (n+1)} (hq : Quotient g h p q)
    (Q : Submodule L (Fin n → L)) :
    finrank L (Q.comap q) = finrank L Q + 1 := by
  have d := dim_map q (Q.comap q)
  rw [map_comap_eq_of_surjective hq.onto,inf_eq_right.mpr (LinearMap.ker_le_comap q),
    ker_rank hq.onto] at d
  exact d.symm

theorem before (s : Shape a (n+1) m) {i : ι} {j : Fin k} (lt : j.castSucc < r i) :
    prescribedPivots m (erase a r i) j ≤ (marks s r i).val := by
  have le := s.rows i lt.le
  have := Fin.val_castSucc j
  rw [prescribedPivots,erase,Fin.succAbove_of_castSucc_lt _ _ lt]
  dsimp only [marks]
  omega

theorem retain (s : Shape a (n+1) m) (hq : Quotient g h (marks s r) q)
    (Q : Submodule L (Fin n → L)) (i : ι) (j : Fin k) :
    (((r i).succAbove j).val + 1 ≤
      finrank L ↥(Q.comap q ⊓ steps g a m i ((r i).succAbove j))) ↔
      j.val + 1 ≤ finrank L ↥(Q ⊓ steps h (erase a r) m i j) := by
  rw [steps,steps]
  by_cases lt : j.castSucc < r i
  · have eq : prescribedPivots m (a i) ((r i).succAbove j) =
        prescribedPivots m (erase a r i) j := by
      rw [prescribedPivots,prescribedPivots,erase,Fin.succAbove_of_castSucc_lt _ _ lt,
        Fin.val_castSucc]
    rw [eq,hq.initial_rank Q (before s lt),Fin.succAbove_of_castSucc_lt _ _ lt,Fin.val_castSucc]
  have le := le_of_not_gt lt
  have size := s.size
  have := Fin.val_castSucc j
  have smaller := s.rows i (le.trans j.castSucc_le_succ)
  have bound := s.bound i j.succ
  have eq : prescribedPivots m (a i) ((r i).succAbove j) =
      prescribedPivots m (erase a r i) j + 1 := by
    rw [prescribedPivots,prescribedPivots,erase,Fin.succAbove_of_le_castSucc _ _ le,Fin.val_succ]
    omega
  have lo : (marks s r i).val ≤ prescribedPivots m (erase a r i) j := by
    rw [prescribedPivots,erase,Fin.succAbove_of_le_castSucc _ _ le]
    dsimp only [marks]
    omega
  have hi : prescribedPivots m (erase a r i) j ≤ n := by unfold prescribedPivots; omega
  rw [eq,hq.later_rank Q lo hi,Fin.succAbove_of_le_castSucc _ _ le,Fin.val_succ]
  omega

theorem deleted (s : Shape a (n+1) m) (hq : Quotient g h (marks s r) q)
    {Q : Submodule L (Fin n → L)} (sol : Solution h (erase a r) m Q) (i : ι) :
    (r i).val + 1 ≤ finrank L ↥(Q.comap q ⊓ steps g a m i (r i)) := by
  rw [marked_step s r,hq.later_rank Q le_rfl (by omega),Nat.add_le_add_iff_right]
  by_cases zero : (r i).val = 0
  · rw [zero]; exact Nat.zero_le _
  let j : Fin k := ⟨(r i).val - 1,by omega⟩
  have eq : j.val + 1 = (r i).val := by dsimp [j]; omega
  have lt : j.castSucc < r i := Fin.lt_def.mpr (show j.val < (r i).val by omega)
  exact eq.symm.le.trans ((sol.2 i j).trans (Submodule.finrank_mono
    (inf_le_inf_left Q (flag_mono _ (before s lt)))))

theorem solution_iff (s : Shape a (n+1) m) (hq : Quotient g h (marks s r) q)
    (Q : Submodule L (Fin n → L)) :
    Solution g a m (Q.comap q) ↔ Solution h (erase a r) m Q := by
  rw [Solution,Solution,hq.pull_rank,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨dim,sol⟩
    exact ⟨dim,fun i j => (retain s hq Q i j).mp (sol i _)⟩
  rintro ⟨dim,sol⟩
  refine ⟨dim,fun i j => ?_⟩
  by_cases e : j = r i
  · rw [e]
    exact deleted s hq ⟨dim,sol⟩ i
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq e
  exact (retain s hq Q i u).mpr (sol i u)

def Balanced.equiv (hr : Balanced a m r) (s : Shape a (n+1) m)
    (hq : Quotient g h (marks s r) q) : ↥(solutions h (erase a r) m) ≃ ↥(solutions g a m) where
  toFun Q := ⟨Q.val.comap q,(solution_iff s hq Q.val).mpr Q.property⟩
  invFun H := ⟨H.val.map q,(solution_iff s hq _).mp (by
    rw [comap_map_eq_self (hr.forced s hq H.property)]
    exact H.property)⟩
  left_inv Q := Subtype.ext (map_comap_eq_of_surjective hq.onto Q.val)
  right_inv H := Subtype.ext (comap_map_eq_self (hr.forced s hq H.property))

end ThreePlane.Exchange.Simplify.Common
