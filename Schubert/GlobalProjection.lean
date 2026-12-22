module

public import Schubert.GlobalPlane
public import Schubert.MarkedIncidence

@[expose] public section

/-! # The global marked projection as a morphism of functors

The coefficient rings need not be local or reduced. Tensoring the
inclusions of lines into the two planes is expressed by monotonicity of
the span of their images. No preservation of intersections by base
change is required.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory Descent

variable {R S T α β ι : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fintype α] [Fintype β] {c : ι → ℕ}

def mapInputs (φ : R →+* S) (B : Inputs R α β c) : Inputs S α β c :=
  fun i => mapPlane φ (B i)

def mapFiber (φ : R →+* S) {B : Inputs R α β c} (p : Fiber B) :
    Fiber (mapInputs φ B) :=
  ⟨mapPlane φ p.1, fun i => ⟨mapPlane φ (p.2 i).val,
    le_inf (mapPlane_mono φ ((p.2 i).property.trans inf_le_left))
      (mapPlane_mono φ ((p.2 i).property.trans inf_le_right))⟩⟩

def mapTotal (φ : R →+* S) (p : Total R α β c) : Total S α β c :=
  ⟨mapInputs φ p.1,mapFiber φ p.2⟩

@[simp] theorem project_map (φ : R →+* S) (p : Total R α β c) :
    project (mapTotal φ p) = mapInputs φ (project p) := rfl

@[simp] theorem mapInputs_id (B : Inputs R α β c) :
    mapInputs (RingHom.id R) B = B := funext fun _ => mapPlane_id _

theorem mapInputs_comp (φ : R →+* S) (ψ : S →+* T) (B : Inputs R α β c) :
    mapInputs (ψ.comp φ) B = mapInputs ψ (mapInputs φ B) :=
  funext fun _ => mapPlane_comp _ _ _

@[simp] theorem mapTotal_id (p : Total R α β c) :
    mapTotal (RingHom.id R) p = p :=
  total_ext (mapInputs_id _) (mapPlane_id _) (fun _ => mapPlane_id _)

theorem mapTotal_comp (φ : R →+* S) (ψ : S →+* T) (p : Total R α β c) :
    mapTotal (ψ.comp φ) p = mapTotal ψ (mapTotal φ p) :=
  total_ext (mapInputs_comp _ _ _) (mapPlane_comp _ _ _) (fun _ => mapPlane_comp _ _ _)

section Bundled
universe u
variable (α β : Type u) [Fintype α] [Fintype β] {ι : Type u} (c : ι → ℕ)

/-- Product of the input Grassmannians, evaluated on commutative rings. -/
def baseFunctor : CommRingCat.{u} ⥤ Type u where
  obj A := Inputs A α β c
  map φ := ↾mapInputs φ.hom
  map_id _ := by apply ConcreteCategory.hom_ext; intro B; exact mapInputs_id B
  map_comp φ ψ := by apply ConcreteCategory.hom_ext; intro B; exact mapInputs_comp φ.hom ψ.hom B

/-- Full marked incidence functor. -/
def markedFunctor : CommRingCat.{u} ⥤ Type u where
  obj A := Total A α β c
  map φ := ↾mapTotal φ.hom
  map_id _ := by apply ConcreteCategory.hom_ext; intro p; exact mapTotal_id p
  map_comp φ ψ := by apply ConcreteCategory.hom_ext; intro p; exact mapTotal_comp φ.hom ψ.hom p

/-- Global projection forgetting the solution and all the marked lines. -/
def incidenceMorphism : markedFunctor α β c ⟶ baseFunctor α β c where
  app _ := ↾project
  naturality _ _ _ := rfl

end Bundled
end Schubert.Global
