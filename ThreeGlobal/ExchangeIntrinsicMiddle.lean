module

public import ThreeGlobal.ExchangeIntrinsicMetric
public import ThreeGlobal.ExchangeWreathTransverse

/-!
# Intrinsic complementary pairs at the middle size

Among distinct subsets, a point stabilizer fixes just the complementary
point, when it exists. For two-subsets on four letters this singles out the
only nontrivial nonadjacent relation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j : ℕ}

theorem full_distance (balance : 2*j = Fintype.card Λ) (s t : Subsets Λ j) :
    dist s t = j ↔ s.valᶜ = t.val := by
  constructor
  · intro e
    have eq : s.val \ t.val = s.val := eq_of_subset_of_card_le sdiff_subset
      (s.prop.trans e.symm).le
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_compl.mpr fun h => (mem_sdiff.mp (eq.symm ▸ h : x ∈ s.val \ t.val)).2 hx
    rw [card_compl,s.prop,t.prop]
    omega
  intro e
  rw [dist,← e]
  have eq : s.val \ s.valᶜ = s.val := by
    ext x
    simp
  rw [eq,s.prop]

/-- A normalizing permutation sends complementary subsets to complementary
subsets. This argument works also at the exceptional size (4,2). -/
theorem intrinsic_complement (balance : 2*j = Fintype.card Λ)
    (F : Perm (Subsets Λ j))
    (h : SameAction (subsetAction Λ j) (subsetAction Λ j) F)
    (s t : Subsets Λ j) (ne : s ≠ t) (comp : s.valᶜ = t.val) :
    (F s).valᶜ = (F t).val := by
  apply Wreath.fixed_complement balance.le (F.injective.ne ne)
  intro q fix
  obtain ⟨p,hp⟩ := h.backward q
  have hs : subsetAction Λ j p s = s := F.injective ((hp s).trans fix)
  rw [← hp]
  apply congrArg F
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := p.surjective x
  have eq : p y ∈ (subsetAction Λ j p t).val ↔ y ∈ t.val :=
    tracks_subsetAction Λ j p t y
  have mem : p y ∈ (subsetAction Λ j p s).val ↔ y ∈ s.val :=
    tracks_subsetAction Λ j p s y
  rw [hs] at mem
  rw [eq,← comp,mem_compl,mem_compl,mem]

theorem intrinsic_four (balance : 4 = Fintype.card Λ) (F : Perm (Subsets Λ 2))
    (h : SameAction (subsetAction Λ 2) (subsetAction Λ 2) F) : Preserves F := by
  intro s t
  by_cases eq : s = t
  · simp [eq,dist]
  have bot := dist_positive eq
  have bot' := dist_positive (F.injective.ne eq)
  have top : dist s t ≤ 2 := (card_le_card sdiff_subset).trans s.prop.le
  have top' : dist (F s) (F t) ≤ 2 := (card_le_card sdiff_subset).trans (F s).prop.le
  have test : dist s t = 2 ↔ dist (F s) (F t) = 2 := by
    rw [full_distance balance,full_distance balance]
    refine ⟨intrinsic_complement balance F h s t eq,fun c => ?_⟩
    simpa using intrinsic_complement balance F.symm h.symm (F s) (F t) (F.injective.ne eq) c
  omega

end ThreePlane.Exchange.Letters.Johnson
