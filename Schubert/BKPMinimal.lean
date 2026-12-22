module

public import Schubert.BKPClassify

/-! # Minimal branch count, and the pencil of special divisors -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation BGen BCut
open scoped Classical

variable {k m s : ℕ}

theorem lowered_size (a : Fin s → ℕ) (pos : ∀ i, 0 < a i) (i : Fin s) :
    (∑ j, reduced a i j) + 1 = ∑ j, a j := by
  rw [← Finset.add_sum_erase _ (reduced a i) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, reduced a i j = ∑ j ∈ Finset.univ.erase i, a j :=
    Finset.sum_congr rfl fun j hj => by simp [reduced,(Finset.mem_erase.mp hj).1]
  rw [e,reduced,ite_eq_left rfl]
  have := pos i
  omega

theorem h_of_unit (k m : ℕ) (a : Fin s → ℕ) (i : Fin s) (e : a i = 1) :
    h k m (reduced a i) = number k m a := by
  unfold h number
  rw [Fintype.prod_option]
  congr 2
  rw [← Finset.mul_prod_erase _ (fun j => MvPolynomial.hsymm (Fin k) ℤ (a j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _
      (fun j => MvPolynomial.hsymm (Fin k) ℤ (BCut.add (reduced a i) (some j))) (Finset.mem_univ i)]
  simp [e,BCut.add,reduced]
  left
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

theorem divisors (k m : ℕ) [NeZero k] (hm : 0 < m)
    (a : Fin s → ℕ) (u : ∀ j, a j = 1) (total : ∑ j, a j = k*m) (i : Fin s) :
    2 * g k m (reduced a i) - 2 =
      ((k:ℤ)*m - k - m - 1) * number k m a := by
  have pos : ∀ j, 0 < a j := fun j => by simp [u]
  have cap : ∀ j, a j ≤ m := fun j => by rw [u]; exact hm
  rw [← canonical_eq,canonical,h_of_unit _ _ _ _ (u i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i),qi k m pos cap i,Fintype.card_fin]
  · have e : s = k*m := by simpa [u] using total
    rw [show (s:ℤ) = (k:ℤ)*m by exact_mod_cast e,reduced,ite_eq_left rfl,u]
    norm_num
    ring
  intro j _ ne
  simp [reduced,ne,u]

end Schubert.KP

namespace Schubert.Special
open OneInput PenFlag Presentation BGen KP

/-- No degree computations are needed to tell whether the lower bound
for the number of branch values is attained. -/
theorem one_input_minimum (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) (i : Fin s) :
    let d := number k m a
    let b := BCut.reduced a i
    ∃ γ B : ℕ, (γ:ℤ) = g k m b ∧ (B:ℤ) = 2 * half k m a i ∧
      (0 < γ ↔ highGenus k m b) ∧ (B + 2 = 2*d ↔ ¬ highGenus k m b) ∧
      (2*d ≤ B+2) ∧ BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d γ B ∧
      ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧ ∀ P ∈ U, Result P d γ B := by
  intro d b
  obtain ⟨γ,B,hg,hb,hr,ord,U,gen,_,ok⟩ := one_input_genus k m s a hk hm pos cap total i
  have cp : ∀ j, BCut.reduced a i j ≤ m := by
    intro j
    have := cap j
    unfold BCut.reduced
    split <;> omega
  have test := classify hk hm _ cp ((lowered_size a pos i).trans total)
  have e : 0 < γ ↔ highGenus k m b := by rw [← test,← hg]; omega
  refine ⟨γ,B,hg,hb,e,?_,?_,ord,U,gen,ok⟩
  · rw [← e]
    unfold d
    omega
  unfold d
  omega

theorem one_input_divisors (k m s : ℕ) (a : Fin s → ℕ) (hk : 0 < k) (hm : 0 < m)
    (u : ∀ i, a i = 1) (total : ∑ i, a i = k*m) (i : Fin s) :
    let d := number k m a
    ∃ γ B : ℕ, 2 * (γ:ℤ) - 2 = ((k:ℤ)*m - k - m - 1) * d ∧
      (B:ℤ) = ((k:ℤ)-1)*(m-1:ℤ)*d ∧
      BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d γ B := by
  let := (⟨hk.ne'⟩ : NeZero k)
  have pos : ∀ j, 0 < a j := fun j => by simp [u]
  have cap : ∀ j, a j ≤ m := fun j => by rw [u]; exact hm
  obtain ⟨γ,B,hg,_,hr,ord,_⟩ := one_input_genus k m s a hk hm pos cap total i
  have e := divisors k m hm a u total i
  rw [← hg] at e
  refine ⟨γ,B,e,?_,ord⟩
  have eq : (B:ℤ) + 2 = 2 * ((number k m a:ℤ)+γ) := by exact_mod_cast hr
  linear_combination eq + e

end Schubert.Special
