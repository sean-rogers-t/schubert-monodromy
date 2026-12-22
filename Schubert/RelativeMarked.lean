module

public import Schubert.GlobalFiniteness

@[expose] public section

/-! # The base-changed marked scheme on test algebras -/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global

universe u
variable (k : Type u) [Field k] (α β : Type u) [Fintype α] [Fintype β]
    {ι : Type u} [Fintype ι] (a : ι → ℕ)

abbrev Marked := pullback (problem α β a).proj (down k α β a)

abbrev toAbsolute : Marked k α β a ⟶ (problem α β a).X := pullback.fst _ _

abbrev toField : Marked k α β a ⟶ Spec ↧k := projection k α β a ≫ prod.fst

variable {α β a} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem marked_ext {T : Scheme.{u}} {g h : T ⟶ Marked k α β a}
    (hx : g ≫ toAbsolute k α β a = h ≫ toAbsolute k α β a)
    (hb : g ≫ toField k α β a = h ≫ toField k α β a) : g = h := by
  apply pullback.hom_ext hx
  apply prod.hom_ext
  · exact (Category.assoc _ _ _).trans (hb.trans (Category.assoc _ _ _).symm)
  · change (_ ≫ projection k α β a) ≫ down k α β a =
      (_ ≫ projection k α β a) ≫ down k α β a
    rw [Category.assoc,Category.assoc,projection,← pullback.condition,
      ← Category.assoc,← Category.assoc]
    exact congrArg (fun f => f ≫ (problem α β a).proj) hx

def marked (T : Total R α β (Model.inputRanks α β a)) : Spec ↧R ⟶ Marked k α β a :=
  pullback.lift (((problem α β a).source ↧R).symm T)
    (input k (a := a) T.1) (by
      rw [input_down]
      apply ((problem α β a).target ↧R).injective
      rw [Model.proj_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      rfl)

@[simp] theorem marked_projection (T : Total R α β (Model.inputRanks α β a)) :
    marked k (a := a) T ≫ projection k α β a = input k (a := a) T.1 :=
  pullback.lift_snd _ _ _

@[simp] theorem marked_absolute (T : Total R α β (Model.inputRanks α β a)) :
    marked k (a := a) T ≫ toAbsolute k α β a = ((problem α β a).source ↧R).symm T :=
  pullback.lift_fst _ _ _

@[simp] theorem marked_field (T : Total R α β (Model.inputRanks α β a)) :
    marked k (a := a) T ≫ toField k α β a =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  rw [toField,← Category.assoc,marked_projection,input,prod.lift_fst]

theorem marked_natural (φ : R →ₐ[k] S) (T : Total R α β (Model.inputRanks α β a)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ marked k (a := a) T =
      marked k (a := a) (mapTotal φ.toRingHom T) := by
  apply marked_ext
  · rw [Category.assoc,marked_absolute,marked_absolute]
    apply ((problem α β a).source ↧S).injective
    rw [Model.source_nat,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  · rw [Category.assoc,marked_field,marked_field,← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap

theorem marked_fields_cover (z : Marked k α β a) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (T : Total K α β (Model.inputRanks α β a)),
      marked k (a := a) T (IsLocalRing.closedPoint K) = z := by
  let Z := Marked k α β a
  let j := Z.fromSpecResidueField z
  let K := (Z.residueField z).carrier
  let f := Spec.preimage (j ≫ toField k α β a)
  let : Algebra k K := f.hom.toAlgebra
  let T := (problem α β a).source _ (j ≫ toAbsolute k α β a)
  have eq : marked k (a := a) T = j := by
    apply marked_ext
    · rw [marked_absolute]
      exact Equiv.symm_apply_apply _ _
    · rw [marked_field]
      exact Spec.map_preimage _
  refine ⟨K,inferInstance,inferInstance,T,?_⟩
  rw [eq]
  exact Z.fromSpecResidueField_apply _ _

end Schubert.Relative
