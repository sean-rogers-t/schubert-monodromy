module

public import Schubert.BKPLocal
public import Schubert.BKPCount
public import Schubert.BGenFinal

/-! # One extra box recovers the genus and branch count -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

/-- Telescoping the marked box eliminates the excess path count.
The identity holds without the area, positivity or width assumptions. -/
theorem paths_eq (k m : ℕ) [NeZero k] (b : Fin s → ℕ) :
    weightedPaths k m b =
      ((s:ℤ)-k+1) * BGen.h k m b - ∑ j, (BGen.q k m b j : ℤ) := by
  rw [weighted_eq,telescope_count commute local_rule]

theorem paths_genus (k m : ℕ) [NeZero k] (b : Fin s → ℕ) :
    BGen.g k m b = 1 - (BGen.h k m b : ℤ) + weightedPaths k m b := by
  rw [paths_eq,BGen.g,Fintype.card_fin]
  ring

theorem paths_half (k m : ℕ) [NeZero k] (a : Fin s → ℕ)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ m) (i : Fin s) :
    BGen.half k m a i = (number k m a : ℤ) - BGen.h k m (BCut.reduced a i)
      + weightedPaths k m (BCut.reduced a i) := by
  rw [BGen.half_eq _ _ pos cap,paths_genus]
  ring

/-- A consequence for the signed first excess coefficient in the
horizontal-strip rule for lists one box short of the rectangle. -/
theorem enough (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ)
    (cap : ∀ j, b j ≤ m) (tot : (∑ j, b j) + 1 = k*m) :
    (BGen.h k m b : ℤ) ≤ weightedPaths k m b + 1 := by
  let := (⟨hk.ne'⟩ : NeZero k)
  have h := BGen.g_nonneg hk hm b cap tot
  rw [paths_genus] at h
  omega

end Schubert.KP

namespace Schubert.Special
open KP BGen Presentation PenFlag OneInput

theorem one_input_paths (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) (i : Fin s) :
    let b := BCut.reduced a i
    let d := number k m a
    ∃ γ B : ℕ, (γ:ℤ) = 1 - (BGen.h k m b : ℤ) + weightedPaths k m b ∧
      (B:ℤ) = 2 * ((d:ℤ) - BGen.h k m b + weightedPaths k m b) ∧
      BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d γ B ∧
      ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧
        ∀ P ∈ U, Result P d γ B := by
  let := (⟨hk.ne'⟩ : NeZero k)
  obtain ⟨γ,B,gEq,bEq,_,ord,U,gen,_,ok⟩ := one_input_genus k m s a hk hm pos cap total i
  rw [paths_genus] at gEq
  rw [paths_half _ _ _ pos cap] at bEq
  exact ⟨γ,B,gEq,bEq,ord,U,gen,ok⟩

end Schubert.Special
