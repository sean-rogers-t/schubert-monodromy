module

public import ThreeGlobal.ExchangeIntrinsicMiddle
public import ThreeGlobal.ExchangeIntrinsicSupport
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The normalizer of a symmetric subset image preserves exchange distances

Outside the singleton and (4,2) cases, the action itself recognizes the
letter transpositions by minimal support. Their edges give the Johnson
graph and hence its metric. No orientation data need be supplied.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j : ℕ}

theorem intrinsic_step (F : Perm (Subsets Λ j)) (lo : 1 ≤ j)
    (room : j + 3 ≤ Fintype.card Λ)
    (h : SameAction (subsetAction Λ j) (subsetAction Λ j) F)
    (s t : Subsets Λ j) (adj : dist s t = 1) : dist (F s) (F t) = 1 := by
  have ne : s ≠ t := by
    rintro rfl
    simp [dist] at adj
  obtain ⟨p,rfl⟩ := exists_step adj
  have diff : p.1.val ≠ p.2.val := fun e => p.2.prop (e ▸ p.1.prop)
  obtain ⟨x,y,_,move⟩ := conjugate_swap lo room F h diff
  have gap := F.injective.ne ne
  rw [step,move] at gap ⊢
  exact dist_swap (F s) x y gap

/-- Normalizing the symmetric image suffices to preserve every ordered
pair orbit on the j-subsets. -/
theorem intrinsic (F : Perm (Subsets Λ j))
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (h : SameAction (subsetAction Λ j) (subsetAction Λ j) F) : Preserves F := by
  by_cases single : j = 1
  · subst j
    obtain ⟨p,rfl⟩ := singleton_lift F
    exact action_dist p
  by_cases room : j + 3 ≤ Fintype.card Λ
  · apply preserves_of_adj
    intro s t
    refine ⟨intrinsic_step F lo room h s t,fun adj => ?_⟩
    simpa using intrinsic_step F.symm lo room h.symm _ _ adj
  have mid : j = 2 := by omega
  subst j
  exact intrinsic_four (by omega) F h

theorem normalizer_preserves (F : Perm (Subsets Λ j))
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (h : F ∈ Subgroup.normalizer (subsetAction Λ j).range) : Preserves F := by
  apply intrinsic F lo hi
  constructor
  · intro p
    obtain ⟨q,hq⟩ := (Subgroup.mem_normalizer_iff.mp h (subsetAction Λ j p)).mp ⟨p,rfl⟩
    exact ⟨q,fun s => by rw [hq]; simp⟩
  intro q
  obtain ⟨p,hp⟩ := (Subgroup.mem_normalizer_iff''.mp h (subsetAction Λ j q)).mp ⟨q,rfl⟩
  exact ⟨p,fun s => by rw [hp]; simp⟩

end ThreePlane.Exchange.Letters.Johnson
