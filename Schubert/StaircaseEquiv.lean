module

public import Schubert.StaircaseSaturated

@[expose] public section

/-! # Antidiagonal-free supports are precisely the ordinary Pieri paths

Each column of the matrix has at least k + aᵢ supported entries.
The endpoint profiles and total size force all k interlacing paths to
be full and the lower bounds to be equalities. Conversely a horizontal
strip determines which disjoint vertical runs occupy that column.
-/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ} {C : Cells k m s}

def Rows.track (P : Rows k m a) : Track k m s where
  node t j := ⟨P.width t j + (k-1-j.val),by have := P.bound t j; omega⟩
  start j := by simp [P.empty]
  bound t j := by
    change P.width t j + (k-1-j.val) + j.val < k+m
    have := P.bound t j
    omega
  step i j := Nat.add_le_add_right (P.step i j) _
  gap i j l h := by
    change P.width i.succ l + (k-1-l.val) < P.width i.castSucc j + (k-1-j.val)
    have := P.interlace i j l h
    omega

@[simp] theorem Rows.track_width (P : Rows k m a) : P.track.width = P.width := by
  funext t j
  exact Nat.add_sub_cancel (P.width t j) (k-1-j.val)

theorem Rows.valid (P : Rows k m a) : Valid a P.track.cells := by
  refine ⟨fun i => ?_,P.track.avoids⟩
  have e := P.track.cells_card i
  rw [Track.area,Track.area,P.track_width,P.size] at e
  omega

theorem Valid.recover (h : Valid a C) (total : ∑ i, a i = k*m) :
    (h.toRows total).track.cells = C := by
  have en : (h.toRows total).track.node = (profile C).node := by
    funext t j
    exact Fin.ext ((profile C).val_eq t j).symm
  refine Eq.trans ?_ (h.saturated total).1
  exact congrArg (fun N : Fin (s+1) → Fin k → Fin (k+m) => fun i : Fin s =>
    univ.biUnion (fun j => Icc (N i.castSucc j) (N i.succ j))) en

def supportEquiv (total : ∑ i, a i = k*m) : Rows k m a ≃ {C : Cells k m s // Valid a C} where
  toFun P := ⟨P.track.cells,P.valid⟩
  invFun C := C.property.toRows total
  right_inv C := Subtype.ext (C.property.recover total)
  left_inv P := by
    have h := P.valid.recover total
    have n := (P.valid.toRows total).track.same_nodes h
    apply Rows.ext
    change (P.valid.toRows total).width = P.width
    rw [← Rows.track_width,← P.track_width]
    exact congrArg (fun N : Fin (s+1) → Fin k → Fin (k+m) =>
      fun t j => (N t j).val - (k-1-j.val)) n

/-- Exact combinatorial equivalence, without any intersection-theoretic assumption. -/
def equiv (total : ∑ i, a i = k*m) :
    Pieri.Path k m a ≃ {C : Cells k m s // Valid a C} :=
  rowEquiv.trans (supportEquiv total)

theorem card (total : ∑ i, a i = k*m) :
    Nat.card {C : Cells k m s // Valid a C} = Pieri.degree k m a :=
  Nat.card_congr (equiv total).symm

end Schubert.Staircase
