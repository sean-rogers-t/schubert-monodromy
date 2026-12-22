module

public import Schubert.WitnessNeighborhood
public import Schubert.RelativeMarked
public import Schubert.InputFiniteType

@[expose] public section

/-!
# An étale neighborhood of a transverse marked solution

Work over the chosen field. The test point on the pullback remembers
its structural map to the field, as required in the rational-point
criterion. No assertion of finiteness at this particular target is used.
-/

noncomputable section
namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Witness

universe u
variable (k α β : Type u) [Field k] [Fintype α] [Fintype β]
    {ι : Type u} [Fintype ι] (a : ι → ℕ)

theorem projection_finite_presentation : LocallyOfFinitePresentation (projection k α β a) := by
  have : LocallyOfFinitePresentation (problem α β a).proj := (problem α β a).finite_presentation
  exact inferInstanceAs (LocallyOfFinitePresentation
    (pullback.snd (problem α β a).proj (down k α β a)))

theorem etale_at_marked (x : Spec ↧k ⟶ Marked k α β a)
    (hx : x ≫ toField k α β a = 𝟙 _)
    (lifts : LocalLiftsAt (problem α β a).proj (x ≫ toAbsolute k α β a)) :
    ∃ U : (Marked k α β a).Opens, Set.range x ⊆ U ∧ Etale (U.ι ≫ projection k α β a) := by
  have := projection_finite_presentation k α β a
  exact etale_neighborhood _ x (local_lifts_pullback lifts (down k α β a) x rfl) prod.fst hx

/-- The marked projection is étale on a nonempty source open. -/
theorem etale_open [Infinite k] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ U : (Marked k α β a).Opens, (U : Set (Marked k α β a)).Nonempty ∧ Etale (U.ι ≫ projection k α β a) := by
  obtain ⟨t,ht⟩ := exists_local_lifting_point k α β a hk hm cap total
  let y := prod.lift (𝟙 (Spec ↧k)) (t ≫ (problem α β a).proj)
  have sq : t ≫ (problem α β a).proj = y ≫ down k α β a := (prod.lift_snd _ _).symm
  let x : Spec ↧k ⟶ Marked k α β a := pullback.lift t y sq
  have field : x ≫ toField k α β a = 𝟙 _ := by
    change x ≫ pullback.snd _ _ ≫ prod.fst = _
    rw [← Category.assoc,show x ≫ pullback.snd _ _ = y from pullback.lift_snd _ _ _]
    exact prod.lift_fst _ _
  have lift : LocalLiftsAt (problem α β a).proj (x ≫ toAbsolute k α β a) := by
    rw [show x ≫ toAbsolute k α β a = t from pullback.lift_fst _ _ _]
    exact ht
  obtain ⟨U,hU,he⟩ := etale_at_marked k α β a x field lift
  exact ⟨U,⟨_,hU ⟨IsLocalRing.closedPoint k,rfl⟩⟩,he⟩

end Schubert.Relative
