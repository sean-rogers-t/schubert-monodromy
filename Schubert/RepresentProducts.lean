module

public import Schubert.GlobalProjection
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public section

/-! # Representing the ambient products

A representing scheme for each individual Grassmannian gives
representing schemes for the product of input Grassmannians and the
larger product containing the solution and marked lines. The incidence
equations are imposed separately.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Descent

universe u

/-- The assumed models of individual Grassmannians, indexed by quotient rank. -/
structure GrassModels (α β : Type u) [Fintype α] [Fintype β] where
  G : ℕ → Scheme.{u}
  points : ∀ (n : ℕ) (R : CommRingCat.{u}), (Spec R ⟶ G n) ≃ Plane R α β n
  natural : ∀ (n : ℕ) {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ G n),
    points n S (Spec.map φ ≫ x) = mapPlane φ.hom (points n R x)

namespace GrassModels

def mapsPi {J : Type u} [Finite J] (X : Scheme.{u}) (F : J → Scheme.{u}) :
    (X ⟶ ∏ᶜ F) ≃ (∀ j, X ⟶ F j) where
  toFun f j := f ≫ Limits.Pi.π F j
  invFun p := Limits.Pi.lift p
  left_inv _ := Limits.Pi.hom_ext _ _ (fun j => Limits.Pi.lift_comp_π _ j)
  right_inv p := funext (Limits.Pi.lift_comp_π p)

def mapsPair (X Y Z : Scheme.{u}) :
    (X ⟶ Y ⨯ Z) ≃ (X ⟶ Y) × (X ⟶ Z) where
  toFun f := (f ≫ prod.fst,f ≫ prod.snd)
  invFun p := prod.lift p.1 p.2
  left_inv _ := prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)
  right_inv _ := Prod.ext (prod.lift_fst _ _) (prod.lift_snd _ _)

variable {α β ι : Type u} [Fintype α] [Fintype β] [Finite ι]
  (D : GrassModels α β) (c : ι → ℕ)

/-- The target scheme of inputs. -/
abbrev base : Scheme.{u} := ∏ᶜ fun i => D.G (c i)

def baseEquiv (R : CommRingCat.{u}) : (Spec R ⟶ D.base c) ≃ Inputs R α β c :=
  (mapsPi (Spec R) (fun i => D.G (c i))).trans
    (Equiv.piCongrRight (fun i => D.points (c i) R))

theorem base_nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.base c) :
    D.baseEquiv c S (Spec.map φ ≫ x) = mapInputs φ.hom (D.baseEquiv c R x) := by
  funext i
  change D.points (c i) S ((Spec.map φ ≫ x) ≫ Limits.Pi.π (fun i => D.G (c i)) i) =
    mapPlane φ.hom (D.points (c i) R (x ≫ Limits.Pi.π (fun i => D.G (c i)) i))
  rw [Category.assoc,D.natural]

/-- Inputs, candidate solution and one line for each incidence condition. -/
abbrev amb : Scheme.{u} :=
  D.base c ⨯ (D.G (Fintype.card β) ⨯
    D.base (fun _ : ι => Fintype.card α + Fintype.card β - 1))

def ambEquiv (R : CommRingCat.{u}) :
    (Spec R ⟶ D.amb c) ≃
      Inputs R α β c × Plane R α β (Fintype.card β) × (ι → Line R α β) :=
  (mapsPair (Spec R) _ _).trans (Equiv.prodCongr (D.baseEquiv c R)
    ((mapsPair (Spec R) _ _).trans (Equiv.prodCongr (D.points (Fintype.card β) R)
      (D.baseEquiv (fun _ : ι => Fintype.card α + Fintype.card β - 1) R))))

theorem amb_nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.amb c) :
    D.ambEquiv c S (Spec.map φ ≫ x) =
      (mapInputs φ.hom (D.ambEquiv c R x).1,
       mapPlane φ.hom (D.ambEquiv c R x).2.1,
       fun i => mapPlane φ.hom ((D.ambEquiv c R x).2.2 i)) := by
  let d := fun _ : ι => Fintype.card α + Fintype.card β - 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change D.baseEquiv c S ((Spec.map φ ≫ x) ≫ prod.fst) =
      mapInputs φ.hom (D.baseEquiv c R (x ≫ prod.fst))
    rw [Category.assoc,D.base_nat]
  · change D.points (Fintype.card β) S (((Spec.map φ ≫ x) ≫ prod.snd) ≫ prod.fst) =
      mapPlane φ.hom (D.points (Fintype.card β) R ((x ≫ prod.snd) ≫ prod.fst))
    simp only [Category.assoc,D.natural]
  · change D.baseEquiv d S (((Spec.map φ ≫ x) ≫ prod.snd) ≫ prod.snd) =
      mapInputs φ.hom (D.baseEquiv d R ((x ≫ prod.snd) ≫ prod.snd))
    simp only [Category.assoc,D.base_nat]

end GrassModels
end Schubert.Global
