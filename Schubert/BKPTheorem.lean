module

public import Schubert.BKPStrict
public import Schubert.BKPReduce
public import Schubert.BKPSwap

/-! # Moving a larger condition. Exact comparison by one more ordinary degree. -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

open BCut BGen

theorem strict_iff (hk : 0 < k) (a : Fin s → ℕ)
    (pos : ∀ l, 0 < a l) (cap : ∀ l, a l ≤ m)
    (total : ∑ l, a l = k*m) (i j : Fin s) (lt : a j < a i) :
    g k m (reduced a j) < g k m (reduced a i) ↔
      number k m (shifted a i j) + 1 < number k m a := by
  let := (⟨hk.ne'⟩ : NeZero k)
  exact criterion_swap k m a pos cap total i j lt
    (fun c p q t => criterion_reduce criterion_sorted hk (pos j) lt (cap i) c p q t)

end Schubert.KP

namespace Schubert.Special
open Presentation KP BGen OneInput

/-- The one-input genus and branch count are weakly increasing in the
moving codimension. For two unequal sizes, strictness is detected by
transferring one box from the smaller to the larger in the original
problem. The degree loss must be at least two. A strip above the width
contributes zero to the shifted degree. -/
theorem one_input_order (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    let d := number k m a
    ∃ γ B : Fin s → ℕ,
      (∀ i, (γ i : ℤ) = g k m (BCut.reduced a i) ∧ (B i : ℤ) = 2 * half k m a i ∧
        BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d (γ i) (B i)) ∧
      ∀ i j, a j ≤ a i →
        γ j ≤ γ i ∧ B j ≤ B i ∧ B i = B j + 2 * (γ i - γ j) ∧
        (γ j < γ i ↔ B j < B i) ∧
        (a j < a i → (B j < B i ↔ number k m (shifted a i j) + 1 < d)) := by
  intro d
  obtain ⟨γ,B,h,mono⟩ := one_input_compare k m s a hk hm pos cap total
  refine ⟨γ,B,h,fun i j le => ?_⟩
  obtain ⟨g',e,f,eq⟩ := mono j i le
  refine ⟨g',e,f,by omega,fun lt => ?_⟩
  have iff := strict_iff hk a pos cap total i j lt
  rw [← (h j).1,← (h i).1] at iff
  unfold d
  omega

end Schubert.Special
