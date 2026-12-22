module

public import Schubert.IncidenceIdeal
public import Schubert.RepresentProducts
public import Schubert.Represented
public import Schubert.ClosedRule

@[expose] public section

/-! # The closed marked incidence scheme

Only the individual quotient Grassmannians are supplied. The two products,
the closed subscheme, and the morphism to the inputs are constructed.
-/

noncomputable section
namespace Schubert.Global.GrassModels
open CategoryTheory AlgebraicGeometry Descent

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Finite ι]
  (D : GrassModels α β) (c : ι → ℕ)

def equations (R : CommRingCat.{u}) (x : Spec R ⟶ D.amb c) : Ideal R :=
  incidenceIdeal (D.ambEquiv c R x)

theorem equations_map {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.amb c) :
    Ideal.map φ.hom (D.equations c R x) = D.equations c S (Spec.map φ ≫ x) := by
  rw [equations,equations,D.amb_nat]
  exact incidenceIdeal_map _ _

theorem exists_closed :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ D.amb c), IsClosedImmersion i ∧
      ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ D.amb c),
        (∃ y : Spec R ⟶ Z, y ≫ i = x) ↔ D.equations c R x = ⊥ :=
  closed_rule _ _ (D.equations_map c)

def marked : Scheme.{u} := (D.exists_closed c).choose
def inclusion : D.marked c ⟶ D.amb c := (D.exists_closed c).choose_spec.choose

instance closed_inclusion : IsClosedImmersion (D.inclusion c) :=
  (D.exists_closed c).choose_spec.choose_spec.1

theorem factors (R : CommRingCat.{u}) (x : Spec R ⟶ D.amb c) :
    (∃ y : Spec R ⟶ D.marked c, y ≫ D.inclusion c = x) ↔ D.equations c R x = ⊥ :=
  (D.exists_closed c).choose_spec.choose_spec.2 R x

def markedEquiv (R : CommRingCat.{u}) : (Spec R ⟶ D.marked c) ≃ Total R α β c := by
  let f := fun (x : Spec R ⟶ D.marked c) =>
    (⟨D.ambEquiv c R (x ≫ D.inclusion c),(D.factors c R _).mp ⟨x,rfl⟩⟩ :
      {p : AmbientTuple R α β c // incidenceIdeal p = ⊥})
  refine (Equiv.ofBijective f ⟨?_,?_⟩).trans (totalEquiv R α β c).symm
  · intro x y h
    exact (cancel_mono (D.inclusion c)).mp ((D.ambEquiv c R).injective (congrArg Subtype.val h))
  · rintro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := (D.factors c R ((D.ambEquiv c R).symm p)).mpr (by
      rw [equations,Equiv.apply_symm_apply]
      exact hp)
    exact ⟨x,Subtype.ext ((congrArg (D.ambEquiv c R) hx).trans (Equiv.apply_symm_apply _ _))⟩

theorem marked_eq (R : CommRingCat.{u}) (x : Spec R ⟶ D.marked c) :
    (totalEquiv R α β c (D.markedEquiv c R x)).val = D.ambEquiv c R (x ≫ D.inclusion c) := by
  unfold markedEquiv
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem marked_nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.marked c) :
    D.markedEquiv c S (Spec.map φ ≫ x) = mapTotal φ.hom (D.markedEquiv c R x) := by
  apply (totalEquiv S α β c).injective
  apply Subtype.ext
  rw [totalEquiv_map,marked_eq,marked_eq,Category.assoc,D.amb_nat]
  rfl

/-- The full incidence model from the individual Grassmannians. -/
def model : Model α β c where
  X := D.marked c
  Y := D.base c
  source := D.markedEquiv c
  target := D.baseEquiv c
  source_nat := D.marked_nat c
  target_nat := D.base_nat c

end Schubert.Global.GrassModels
