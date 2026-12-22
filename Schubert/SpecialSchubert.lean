module

public import Schubert.SpecialDirect
public import Schubert.AnalyticPlaneChart
public import Schubert.PresentationPerfect

@[expose] public section

/-!
# Statement with numerical parameters

This is an application of the arbitrary finite-index theorem to ordinary
integers k, m and s. It exposes all size hypotheses and takes the degree
directly from the integral. There are no geometric inputs to supply.
-/

noncomputable section
namespace Schubert.Special
open AlgebraicGeometry Global Divisorial Presentation Analytic Module

theorem schubert (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m)
    (total : ∑ i, a i = k*m) :
    letI : NeZero k := ⟨hk.ne'⟩
    let z := integrate k m (∏ i, sigma k m (a i))
    let d := z.toNat
    (∀ (B : Space (Fin k) (Fin m) a) i,
      finrank ℂ (B i).toSubmodule = m + 1 - a i) ∧
    0 < z ∧ (d = 1 ↔ s ≤ k + 1 ∨ k ≤ (Finset.univ.filter fun i => a i = m).card + 1) ∧
    FullAction (Fin k) (Fin m) a d ∧
    (∀ B : Locus (Fin k) (Fin m) a, DegreeAt (a:=a) B.val d) ∧
    (d = 1 → branchSet ℂ (Fin k) (Fin m) a = ∅ ∧
      Etale (Relative.projection ℂ (Fin k) (Fin m) a ∣_ Relative.finiteOpen ℂ (Fin k) (Fin m) a)) ∧
    (1 < d → ReducedDivisor (Fin k) (Fin m) a ∧ SimpleBranch (Fin k) (Fin m) a d ∧
      BranchCycles (Fin k) (Fin m) a d) := by
  let : NeZero k := ⟨hk.ne'⟩
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have cap' : ∀ i, a i ≤ Fintype.card (Fin m) := by simpa
  have total' : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  obtain ⟨_,hp,act,tr,one,many⟩ := direct hk' hm' pos cap' total'
  obtain ⟨_,_,_,crit,_⟩ := main hk' hm' pos cap' total'
  simp only [Boundary.Small,Fintype.card_fin] at hp act tr one many crit
  dsimp only
  rw [degree_formula,Int.toNat_natCast]
  refine ⟨?_,by exact_mod_cast hp,crit,act,tr,one,many⟩
  intro B i
  have dim := GrassField.dimension (B i)
  simp only [Model.inputRanks, finrank_prod,finrank_pi,Fintype.card_fin] at dim
  have := cap i
  omega

end Schubert.Special
