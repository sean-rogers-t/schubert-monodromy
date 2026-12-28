import ThreeGlobal.ExchangeAdjacent

namespace PartitionAdjacent

open ThreePlane.Exchange.Letters ThreePlane.Exchange.Wreath

theorem any_labels {Λ I : Type} [Fintype Λ] [DecidableEq Λ] [Fintype I]
    {j : ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    (∃ f : I → Subsets Λ j, ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1) ↔
      Fintype.card I ≤ Fintype.card Λ - j + 1 := by
  let e := Fintype.equivFin I
  rw [← adjacent_clique lo hi]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f ∘ e.symm,fun i l ne => h _ _ (e.symm.injective.ne ne)⟩
  rintro ⟨f,h⟩
  exact ⟨f ∘ e,fun i l ne => h _ _ (e.injective.ne ne)⟩

def fits (n j t : ℕ) : Prop :=
  ∃ f : Fin t → Subsets (Fin n) j, ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1

theorem size (n j t : ℕ) (lo : 1 ≤ j) (hi : 2*j ≤ n) :
    fits n j t ↔ t ≤ n-j+1 := by
  simpa only [fits,Fintype.card_fin] using
    (adjacent_clique (Λ := Fin n) (t := t) lo (by rw [Fintype.card_fin]; exact hi))

example : fits 2 1 0 := (size _ _ _ (by decide) (by decide)).mpr (by decide)
example : fits 2 1 1 := (size _ _ _ (by decide) (by decide)).mpr (by decide)
example : fits 7 1 7 := (size _ _ _ (by decide) (by decide)).mpr (by decide)
example : ¬ fits 7 1 8 := mt (size _ _ _ (by decide) (by decide)).mp (by decide)
example : fits 6 3 4 := (size _ _ _ (by decide) (by decide)).mpr (by decide)
example : ¬ fits 6 3 5 := mt (size _ _ _ (by decide) (by decide)).mp (by decide)
example : fits 11 3 9 := (size _ _ _ (by decide) (by decide)).mpr (by decide)
example : ¬ fits 11 3 10 := mt (size _ _ _ (by decide) (by decide)).mp (by decide)

#print axioms ThreePlane.Exchange.Wreath.adjacent_clique

end PartitionAdjacent
