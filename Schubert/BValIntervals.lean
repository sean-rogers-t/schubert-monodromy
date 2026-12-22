module

public import Schubert.BValMatched

@[expose] public section

/-! # Consecutive closed arcs of the equator -/

noncomputable section
namespace Schubert.BVal

open Set

/-- The n bad parameters cut the interval into n+1 arcs.
The two endpoints represent the same regular point at infinity. -/
structure Arcs (T : Finset ℝ) where
  v : Fin (T.card + 2) → ℝ
  order : StrictMono v
  first : v 0 = -1
  last : v (Fin.last (T.card + 1)) = 1
  bad : ∀ t, t ∈ T ↔ ∃ i : Fin T.card, v i.castSucc.succ = t

namespace Arcs

variable {T : Finset ℝ}

theorem exists_of_inside (h : ∀ t ∈ T, t ∈ Ioo (-1) 1) : Nonempty (Arcs T) := by
  let a := T.orderEmbOfFin rfl
  have bounds (i) := h (a i) (T.orderEmbOfFin_mem rfl i)
  let b : Fin (T.card + 1) → ℝ := Fin.snoc (α:=fun _ => ℝ) a 1
  have endB : b (Fin.last T.card) = 1 := Fin.snoc_last _ _
  have cast (i) : b i.castSucc = a i := Fin.snoc_castSucc _ _ _
  have mb : StrictMono b := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [cast,endB]; exact (bounds i).2
      | cast j => rw [cast,cast]; exact a.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  let v : Fin (T.card + 2) → ℝ := Fin.cons (α:=fun _ => ℝ) (-1) b
  have zero : v 0 = -1 := Fin.cons_zero _ _
  have step (i) : v i.succ = b i := Fin.cons_succ _ _ _
  refine ⟨v,?_,zero,(step (Fin.last T.card)).trans endB,?_⟩
  · intro i j hij
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        rw [zero,step]
        induction j using Fin.lastCases with
        | last => rw [endB]; exact neg_lt_self zero_lt_one
        | cast j => rw [cast]; exact (bounds j).1
      | succ i => rw [step,step]; exact mb (Fin.succ_lt_succ_iff.mp hij)
  · intro t
    simp only [step,cast]
    exact Set.ext_iff.mp (T.range_orderEmbOfFin rfl).symm t

variable (A : Arcs T)

def arc (j : Fin (T.card+1)) := Icc (A.v j.castSucc) (A.v j.succ)

theorem vertex_inside (j) : A.v j ∈ Icc (-1) 1 := by
  rw [← A.first,← A.last]
  exact ⟨A.order.monotone (Fin.zero_le _),A.order.monotone (Fin.le_last _)⟩

theorem arc_inside (j) : A.arc j ⊆ Icc (-1) 1 :=
  Icc_subset_Icc (A.vertex_inside _).1 (A.vertex_inside _).2

theorem interiors_regular (j : Fin (T.card+1)) (t : ℝ)
    (ht : t ∈ Ioo (A.v j.castSucc) (A.v j.succ)) : t ∉ T := by
  intro bad
  obtain ⟨i,rfl⟩ := (A.bad t).mp bad
  have h₁ := A.order.lt_iff_lt.mp ht.1
  have h₂ := A.order.lt_iff_lt.mp ht.2
  simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h₁ h₂
  omega

theorem cover (t : ℝ) (ht : t ∈ Icc (-1) 1) : ∃ j, t ∈ A.arc j := by
  by_contra! h
  have le (j : Fin (T.card+2)) : A.v j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [A.first]; exact ht.1
    | succ j ih =>
      exact (lt_of_not_ge fun ht => h j ⟨ih,ht⟩).le
  exact h (Fin.last T.card) ⟨le _,by rw [show (Fin.last T.card).succ = Fin.last (T.card+1) from rfl,A.last]; exact ht.2⟩

end Arcs
end Schubert.BVal

