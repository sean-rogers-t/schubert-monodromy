module

public import Schubert.IntersectionPullback

@[expose] public section

/-! # Simultaneous intersection of the determinantal conditions -/

noncomputable section
namespace Schubert.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Global Relative

universe u

variable {k K α β ι : Type u} [Field k] [Field K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (B : Inputs K α β (Model.inputRanks α β a))


abbrev variety (α β : Type u) [Fintype α] [Fintype β] :=
  (Atlas.grassModels α β).G (Fintype.card β)

abbrev fiber := pullback (projection K α β a) (input K (a:=a) B)

abbrev toField : fiber B ⟶ Spec ↧K := pullback.snd _ _

abbrev toAbsolute : fiber B ⟶ (problem α β a).X :=
  pullback.fst _ _ ≫ pullback.fst _ _

abbrev test : Spec ↧K ⟶ (problem α β a).Y :=
  ((problem α β a).target ↧K).symm B

def inclusion : fiber B ⟶ Spec ↧K ⨯ variety α β :=
  prod.lift (toField B) (toAbsolute B ≫
    (Atlas.grassModels α β).solutionMap (Model.inputRanks α β a))

theorem absolute : IsPullback (toAbsolute B) (toField B) (problem α β a).proj (test B) := by
  have eq := (IsPullback.of_hasPullback (projection K α β a) (input K (a:=a) B)).paste_horiz
    (IsPullback.of_hasPullback (problem α β a).proj (down K α β a))
  rw [input_down] at eq
  exact eq

variable (dim : 0 < Fintype.card α + Fintype.card β)
    (fin : input K (a:=a) B (closedPoint K) ∈ finiteOpen K α β a)

include fin in
theorem restricted_base : ∃ q : Spec ↧K ⟶ (problem α β a).finiteLocus.toScheme,
    q ≫ (problem α β a).finiteLocus.ι = test B := by
  have mem : test B (closedPoint K) ∈ (problem α β a).finiteLocus := by
    change (input K (a:=a) B ≫ down K α β a) (closedPoint K) ∈ (problem α β a).finiteLocus at fin
    rw [input_down] at fin
    exact fin
  have lt : Set.range (test B) ⊆ Set.range (problem α β a).finiteLocus.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (closedPoint K)]
    exact mem
  exact ⟨_,IsOpenImmersion.lift_fac _ _ lt⟩

include dim fin in
theorem closed : IsClosedImmersion (inclusion B) := by
  obtain ⟨q,eq⟩ := restricted_base B fin
  have pb := absolute B
  rw [← eq] at pb
  obtain ⟨r,sq⟩ := base_change
    ((Atlas.grassModels α β).solutionMap (Model.inputRanks α β a)) q pb
  exact MorphismProperty.of_isPullback sq.flip
    ((Atlas.grassModels α β).unmark_closed dim (Model.inputRanks α β a))

/- No marks occur on the right. The equations apply to tests with
nilpotents and to all residue extensions. -/
include dim fin in
theorem minors {R : CommRingCat.{u}} [IsLocalRing R]
    (s : Spec R ⟶ Spec ↧K ⨯ variety α β) :
    (∃ x, x ≫ inclusion B = s) ↔
    ∀ i, Determinantal ((Atlas.grassModels α β).points _ R (s ≫ prod.snd))
      (mapInputs (Spec.preimage (s ≫ prod.fst)).hom B i) := by
  obtain ⟨q,eq⟩ := restricted_base B fin
  have pb := absolute B
  rw [← eq] at pb
  let D := Atlas.grassModels α β
  let c := Model.inputRanks α β a
  refine (lift_equiv (D.solutionMap c) q pb s).trans
    ((D.local_unmark_iff dim c _).trans ?_)
  unfold GrassModels.unmarkedEquations
  simp only [Category.assoc]
  erw [prod.map_fst_assoc q (𝟙 (D.G (Fintype.card β))),
    prod.map_snd q (𝟙 (D.G (Fintype.card β))),Category.comp_id]
  have ht : (problem α β a).target R (s ≫ prod.fst ≫ q ≫ (problem α β a).finiteLocus.ι) =
      mapInputs (Spec.preimage (s ≫ prod.fst)).hom B := by
    rw [eq,← Category.assoc,← Spec.map_preimage (s ≫ prod.fst),Model.target_nat]
    simp [test,Spec.map_preimage]
  exact iff_of_eq (congrArg (fun A => ∀ i, Determinantal (D.points _ R (s ≫ prod.snd)) (A i)) ht)

end Schubert.Intersection
