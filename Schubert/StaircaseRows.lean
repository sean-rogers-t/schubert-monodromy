module

public import Schubert.StaircaseConjugate

@[expose] public section

/-! # Equivalent row-length formulation of horizontal-strip chains -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

@[ext] structure Rows (k m : ℕ) (a : Fin s → ℕ) where
  width : Fin (s+1) → Fin k → ℕ
  bound : ∀ t j, width t j ≤ m
  empty : ∀ j, width 0 j = 0
  full : ∀ j, width (Fin.last s) j = m
  anti : ∀ t, Antitone (width t)
  step : ∀ i : Fin s, ∀ j, width i.castSucc j ≤ width i.succ j
  interlace : ∀ i : Fin s, ∀ j r, j < r → width i.succ r ≤ width i.castSucc j
  size : ∀ i : Fin s, ∑ j, width i.succ j = (∑ j, width i.castSucc j) + a i

def toRows (P : Pieri.Path k m a) : Rows k m a where
  width t := flipShape k (P.height t)
  bound t := flip_bound _
  empty j := by simp [flipShape,P.empty]
  full j := by simp [flipShape,P.full]
  anti t := flip_anti _
  step i := flip_mono (fun l => (P.step i l).1)
  interlace i := interlace_of_strip (fun l => (P.step i l).2)
  size i := by
    rw [sum_flip (P.partition _) (P.bound _),sum_flip (P.partition _) (P.bound _),P.size]

def ofRows (P : Rows k m a) : Pieri.Path k m a where
  height t := flipShape m (P.width t)
  bound t := flip_bound _
  empty l := by simp [flipShape,P.empty]
  full l := by simp [flipShape,P.full]
  partition t := flip_anti _
  step i l := ⟨flip_mono (P.step i) l,strip_of_interlace (P.anti _) (P.anti _) (P.interlace i) l⟩
  size i := by rw [sum_flip (P.anti _) (P.bound _),sum_flip (P.anti _) (P.bound _),P.size]

def rowEquiv : Pieri.Path k m a ≃ Rows k m a where
  toFun := toRows
  invFun := ofRows
  left_inv P := Pieri.Path.ext (funext fun t => flip_flip (P.partition t) (P.bound t))
  right_inv P := Rows.ext (funext fun t => flip_flip (P.anti t) (P.bound t))

end Schubert.Staircase
