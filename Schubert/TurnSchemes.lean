module

public import Schubert.TurnPlanes
public import Schubert.RelativeMarked

@[expose] public section

/-! # Row permutations induce automorphisms of the actual projection -/

noncomputable section
namespace Schubert.Reindex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global Relative

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ}
    (D : Model α β c) (p : Equiv.Perm (α ⊕ β))

theorem row_source_exists : ∃ f : D.X ⟶ D.X, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ D.X),
    D.source R (x ≫ f) = turnTotal p (D.source R x) := by
  let t := fun (R : CommRingCat.{u}) (x : Spec R ⟶ D.X) =>
    (D.source R).symm (turnTotal p (D.source R x))
  have nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.X) :
      t S (Spec.map φ ≫ x) = Spec.map φ ≫ t R x := by
    apply (D.source S).injective
    simp only [t,Model.source_nat,Equiv.apply_symm_apply,turnTotal_natural]
  obtain ⟨f,hf,_⟩ := affineYoneda t nat
  exact ⟨f, fun R x => by rw [hf]; exact Equiv.apply_symm_apply _ _⟩

theorem row_target_exists : ∃ f : D.Y ⟶ D.Y, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ D.Y),
    D.target R (x ≫ f) = turnInputs p (D.target R x) := by
  let t := fun (R : CommRingCat.{u}) (x : Spec R ⟶ D.Y) =>
    (D.target R).symm (turnInputs p (D.target R x))
  have nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.Y) :
      t S (Spec.map φ ≫ x) = Spec.map φ ≫ t R x := by
    apply (D.target S).injective
    simp only [t,Model.target_nat,Equiv.apply_symm_apply,turnInputs_natural]
  obtain ⟨f,hf,_⟩ := affineYoneda t nat
  exact ⟨f, fun R x => by rw [hf]; exact Equiv.apply_symm_apply _ _⟩

def rowSource : D.X ⟶ D.X := (row_source_exists D p).choose
def rowTarget : D.Y ⟶ D.Y := (row_target_exists D p).choose

theorem row_source (R : CommRingCat.{u}) (x : Spec R ⟶ D.X) :
    D.source R (x ≫ rowSource D p) = turnTotal p (D.source R x) :=
  (row_source_exists D p).choose_spec _ _

theorem row_target (R : CommRingCat.{u}) (x : Spec R ⟶ D.Y) :
    D.target R (x ≫ rowTarget D p) = turnInputs p (D.target R x) :=
  (row_target_exists D p).choose_spec _ _

theorem row_source_inv : rowSource D p ≫ rowSource D p.symm = 𝟙 _ := by
  apply affine_ext
  intro R x
  apply (D.source R).injective
  rw [← Category.assoc,row_source,row_source,turnTotal_inverse,Category.comp_id]

theorem row_target_inv : rowTarget D p ≫ rowTarget D p.symm = 𝟙 _ := by
  apply affine_ext
  intro R x
  apply (D.target R).injective
  rw [← Category.assoc,row_target,row_target,turnInputs_inverse,Category.comp_id]

instance : IsIso (rowSource D p) :=
  ⟨rowSource D p.symm,row_source_inv D p,row_source_inv D p.symm⟩
instance : IsIso (rowTarget D p) :=
  ⟨rowTarget D p.symm,row_target_inv D p,row_target_inv D p.symm⟩

theorem row_proj : D.proj ≫ rowTarget D p = rowSource D p ≫ D.proj := by
  apply affine_ext
  intro R x
  apply (D.target R).injective
  rw [← Category.assoc,← Category.assoc,row_target,Model.proj_apply,Model.proj_apply,row_source]
  rfl

section Over
variable (k : Type u) [Field k] [Fintype ι] (a : ι → ℕ)

abbrev turnBase : Base k α β a ⟶ Base k α β a :=
  prod.map (𝟙 _) (rowTarget (problem α β a) p)

abbrev turnMarked : Relative.Marked k α β a ⟶ Relative.Marked k α β a :=
  pullback.map _ _ _ _ (rowSource (problem α β a) p)
    (turnBase p k a) (rowTarget (problem α β a) p) (row_proj _ p)
    (prod.map_snd _ _).symm

theorem turn_projection :
    turnMarked p k a ≫ projection k α β a = projection k α β a ≫ turnBase p k a :=
  pullback.lift_snd _ _ _

theorem turn_absolute :
    turnMarked p k a ≫ toAbsolute k α β a =
      toAbsolute k α β a ≫ rowSource (problem α β a) p :=
  pullback.lift_fst _ _ _

variable {K : Type u} [Field K] [Algebra k K]

theorem turn_input (B : Inputs K α β (Model.inputRanks α β a)) :
    input k (a := a) B ≫ turnBase p k a = input k (a := a) (turnInputs p B) := by
  apply prod.hom_ext
  · simp [turnBase,input]
  · rw [Category.assoc,turnBase,prod.map_snd,← Category.assoc]
    change (_ ≫ down k α β a) ≫ _ = _ ≫ down k α β a
    rw [input_down,input_down]
    apply ((problem α β a).target ↧K).injective
    rw [row_target,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem turn_marked (T : Total K α β (Model.inputRanks α β a)) :
    marked k (a := a) T ≫ turnMarked p k a = marked k (a := a) (turnTotal p T) := by
  apply marked_ext
  · rw [Category.assoc,turn_absolute,← Category.assoc,marked_absolute,marked_absolute]
    apply ((problem α β a).source ↧K).injective
    rw [row_source,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · rw [toField,← Category.assoc,Category.assoc _ (turnMarked _ _ _) _,turn_projection,
      ← Category.assoc,marked_projection,turn_input,← Category.assoc,marked_projection]
    rfl

end Over
end Schubert.Reindex
