module

public import Schubert.StaircaseCells

@[expose] public section

/-! # Cardinality and rigidity of a system of interlacing paths -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

namespace Track

variable (P : Track k m s)

def width (t : Fin (s+1)) (j : Fin k) := (P.node t j).val - (k-1-j.val)

theorem val_eq (t : Fin (s+1)) (j : Fin k) :
    (P.node t j).val = P.width t j + (k-1-j.val) := by
  have h := Fin.le_def.mp (P.monotone j (show (0 : Fin (s+1)) ≤ t from Fin.zero_le _))
  change (P.node 0 j).val ≤ _ at h
  rw [P.start] at h
  exact (Nat.sub_add_cancel h).symm

theorem width_bound (t : Fin (s+1)) (j : Fin k) : P.width t j ≤ m := by
  have h := P.bound t j
  rw [P.val_eq] at h
  omega

theorem width_start (j : Fin k) : P.width 0 j = 0 := by simp [width,P.start]

theorem width_anti (t : Fin (s+1)) : Antitone (P.width t) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    have hi := Fin.lt_def.mp (P.anti t (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
    rw [P.val_eq,P.val_eq,Fin.val_castSucc,Fin.val_succ] at hi
    omega

theorem width_step (i : Fin s) (j : Fin k) : P.width i.castSucc j ≤ P.width i.succ j :=
  Nat.sub_le_sub_right (Fin.le_def.mp (P.step i j)) _

theorem width_gap (i : Fin s) (j l : Fin k) (h : j < l) :
    P.width i.succ l ≤ P.width i.castSucc j := by
  let r : Fin k := ⟨j.val+1,by omega⟩
  refine (P.width_anti i.succ (show r ≤ l from h)).trans ?_
  have hi := Fin.lt_def.mp (P.gap i j r (Nat.lt_succ_self _))
  rw [P.val_eq,P.val_eq,show r.val = j.val+1 by rfl] at hi
  omega

def area (t : Fin (s+1)) := ∑ j, P.width t j

theorem area_bound (t : Fin (s+1)) : P.area t ≤ k*m := by
  simpa [area] using (sum_le_sum (s:=univ) (fun j _ => P.width_bound t j))

theorem area_start : P.area 0 = 0 := by simp [area,P.width_start]

theorem cells_card (i : Fin s) :
    (P.cells i).card + P.area i.castSucc = k + P.area i.succ := by
  rw [cells,card_biUnion (P.disjoint i),area,area,← sum_add_distrib]
  calc
    _ = ∑ j, (1 + P.width i.succ j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [run,Fin.card_Icc,P.val_eq,P.val_eq]
      have := P.width_step i j
      omega
    _ = _ := by simp [sum_add_distrib]

theorem sum_card : ∑ i, (P.cells i).card = s*k + P.area (Fin.last s) := by
  have h := congrArg (fun f : Fin s → ℕ => ∑ i, f i) (funext P.cells_card)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have e := (Fin.sum_univ_castSucc P.area).symm.trans (Fin.sum_univ_succ P.area)
  rw [P.area_start] at e
  omega

theorem same_next {Q : Track k m s} (same : P.cells = Q.cells) (i : Fin s)
    (eq : P.node i.castSucc = Q.node i.castSucc) (j : Fin k) :
    P.node i.succ j ≤ Q.node i.succ j := by
  have mem : P.node i.succ j ∈ Q.cells i := by
    rw [← same,P.mem]; exact ⟨j,P.step i j,le_rfl⟩
  obtain ⟨l,lo,hi⟩ := (Q.mem _ _).mp mem
  rcases lt_or_ge l j with h|h
  · rw [← eq] at lo
    exact False.elim ((P.gap i l j h).not_ge lo)
  · exact hi.trans ((Q.anti _).antitone h)

theorem same_nodes {Q : Track k m s} (same : P.cells = Q.cells) :
    P.node = Q.node := by
  funext t
  induction t using Fin.induction with
  | zero => exact funext fun j => Fin.ext ((P.start j).trans (Q.start j).symm)
  | succ i ih =>
    exact funext fun j => le_antisymm (P.same_next same i ih j)
      (Q.same_next same.symm i ih.symm j)

end Track
end Schubert.Staircase
