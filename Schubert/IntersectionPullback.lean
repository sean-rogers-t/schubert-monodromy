module

public import Schubert.TransverseOpen

@[expose] public section

/-! # An unmarked closed immersion for each finite instance -/

noncomputable section
namespace Schubert.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Global Relative

universe u

variable {X Y A P G : Scheme.{u}}
  {ρ : P ⟶ A} {j : P ⟶ X} {f : X ⟶ Y}
  (g : X ⟶ G) {U : Y.Opens} (q : A ⟶ U.toScheme)

theorem base_change (pb : IsPullback j ρ f (q ≫ U.ι)) :
    ∃ r : P ⟶ (f ⁻¹ᵁ U).toScheme,
    IsPullback (prod.lift ρ (j ≫ g)) r (prod.map q (𝟙 G)) (forgetToProd f g U) := by
  have t := (isPullback_morphismRestrict f U).flip
  have p := IsPullback.of_right' pb t
  refine ⟨t.lift j (ρ ≫ q) (by rw [pb.w,Category.assoc]),IsPullback.of_right ?_ ?_ (IsPullback.of_prod_fst_with_id q G)⟩
  · rw [forgetToProd_fst,prod.lift_fst]
    exact p.flip
  · apply prod.hom_ext
    · simp only [Category.assoc,prod.map_fst,prod.lift_fst_assoc,forgetToProd_fst]
      exact p.w.symm
    · simp only [Category.assoc,prod.map_snd,Category.comp_id,prod.lift_snd,forgetToProd_snd]
      rw [← Category.assoc,t.lift_fst]

theorem lift_equiv {T : Scheme.{u}} (pb : IsPullback j ρ f (q ≫ U.ι)) (s : T ⟶ A ⨯ G) :
    (∃ v, v ≫ prod.lift ρ (j ≫ g) = s) ↔
    ∃ w, w ≫ forgetToProd f g U = s ≫ prod.map q (𝟙 G) := by
  obtain ⟨r,sq⟩ := base_change g q pb
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v ≫ r,by rw [Category.assoc,Category.assoc,sq.w]⟩
  · rintro ⟨w,hw⟩
    exact ⟨sq.lift s w hw.symm,sq.lift_fst _ _ _⟩

end Schubert.Intersection
