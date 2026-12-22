module

public import Schubert.BGenTheorem
public import Schubert.BGenNonneg
public import Schubert.BEval

@[expose] public section

/-! # Applying the executable genus and branch formula to the geometric pencil -/

noncomputable section
namespace Schubert.Special
open OneInput PenFlag Presentation BGen

/-- The three outputs of the executable algorithm are the degree, the dimension
of the holomorphic differentials, and the cardinality of the branch set.
Includes an exact unbranched criterion and the degree-one genus. -/
theorem one_input_evaluate (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) (i : Fin s) :
    letI : NeZero k := ⟨hk.ne'⟩
    ∃ d γ B : ℕ, BEval.evaluate k m a i = (d,(γ:ℤ),(B:ℤ)) ∧
      integrate k m (∏ j, sigma k m (a j)) = (d:ℤ) ∧
      0 < d ∧ B + 2 = 2 * (d + γ) ∧
      (B = 0 ↔ d = 1) ∧ (d = 1 → γ = 0) ∧
      (B = 0 ↔ s ≤ k + 1 ∨ k ≤ (Finset.univ.filter fun j => a j = m).card + 1) ∧
      BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d γ B ∧
      ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧
        ∀ P ∈ U, Result P d γ B := by
  let := (⟨hk.ne'⟩ : NeZero k)
  obtain ⟨γ,B,gEq,bEq,hr,ord,U,gen,_,ok⟩ := one_input_genus k m s a hk hm pos cap total i
  obtain ⟨p,one,_⟩ := pencil k m s a hk hm pos cap total
  rw [degree_formula] at p
  rw [degree_formula,Int.toNat_natCast] at one
  have hd : 0 < number k m a := by omega
  obtain ⟨P,hP⟩ := gen.1
  have H := ok P hP
  have b : 0 < B ↔ 1 < number k m a := by
    rw [← H.branch,Set.ncard_pos H.pencil.finite,H.pencil.nonempty_iff]
  have iff : B = 0 ↔ number k m a = 1 := by omega
  exact ⟨number k m a,γ,B,by rw [BEval.evaluate_eq,gEq,bEq],degree_formula _ _ _,hd,hr,iff,
    fun he => by omega,iff.trans one,ord,U,gen,ok⟩

end Schubert.Special
