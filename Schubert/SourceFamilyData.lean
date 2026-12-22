module

public import Schubert.SourceFamilyColumns

@[expose] public section

/-! # Affine parameters for the marked source

Choose a basis of the solution, marked vectors in those coordinates,
and arbitrary ambient lifts completing the marked vectors to bases of
the inputs. All entries vary independently before requiring full
column ranks. There is no pivot choice common to all solutions.
-/

noncomputable section
namespace Schubert.Parametric
open Descent Reindex Global Module

abbrev Idx (α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  ((α ⊕ β) × α) ⊕ (ι × α) ⊕ (Σ i, (α ⊕ β) × Fin (Fintype.card β - a i))

variable {α β ι R S : Type*} [Fintype α] [Fintype β] [CommRing R] [CommRing S]
  {a : ι → ℕ}

section Data
variable (x : Idx α β a → R)

def solutionColumns (j : α) : Space R α β :=
  (fun r => x (.inl (.inl r,j)),fun s => x (.inl (.inr s,j)))

def mark (i : ι) : Space R α β :=
  columns (solutionColumns x) (fun j => x (.inr (.inl (i,j))))

def lineColumns (i : ι) (_ : Unit) : Space R α β := mark x i

def inputColumns (i : ι) : Unit ⊕ Fin (Fintype.card β - a i) → Space R α β
  | .inl _ => mark x i
  | .inr j => (fun r => x (.inr (.inr ⟨i,.inl r,j⟩)),
      fun s => x (.inr (.inr ⟨i,.inr s,j⟩)))

theorem marked_incidence (i : ι) :
    Submodule.span R (Set.range (lineColumns x i)) ≤
      Submodule.span R (Set.range (solutionColumns x)) ⊓
      Submodule.span R (Set.range (inputColumns x i)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,rfl⟩
  constructor
  · rw [← columns_span]
    exact ⟨_,rfl⟩
  · exact Submodule.subset_span ⟨.inl (),rfl⟩

variable (φ : R →+* S)
omit [Fintype α] in
theorem solutionColumns_map : solutionColumns (φ ∘ x) = mapAmbient φ ∘ solutionColumns x := rfl

theorem mark_map (i : ι) : mark (φ ∘ x) i = mapAmbient φ (mark x i) :=
  (columns_map φ (solutionColumns x) _).symm

theorem lineColumns_map (i : ι) :
    lineColumns (φ ∘ x) i = mapAmbient φ ∘ lineColumns x i :=
  funext fun _ => mark_map x φ i

theorem inputColumns_map (i : ι) :
    inputColumns (φ ∘ x) i = mapAmbient φ ∘ inputColumns x i := by
  funext j
  cases j
  · exact mark_map x φ i
  · rfl

/-- The three ranges equal the actual submodules, including the marks. -/
structure Presents (T : Total R α β (Model.inputRanks α β a)) : Prop where
  sol : T.2.1.toSubmodule = Submodule.span R (Set.range (solutionColumns x))
  line : ∀ i, (T.2.2 i).val.toSubmodule = Submodule.span R (Set.range (lineColumns x i))
  inp : ∀ i, (T.1 i).toSubmodule = Submodule.span R (Set.range (inputColumns x i))

end Data

variable {x : Idx α β a → R} {T U : Total R α β (Model.inputRanks α β a)}

theorem presents_unique (h : Presents x T) (h' : Presents x U) : T = U :=
  total_ext (funext fun i => Grassmannian.ext ((h.inp i).trans (h'.inp i).symm))
    (Grassmannian.ext (h.sol.trans h'.sol.symm))
    (fun i => Grassmannian.ext ((h.line i).trans (h'.line i).symm))

theorem map_span {J : Type*} [Fintype J] {n : ℕ}
    (φ : R →+* S) (P : Plane R α β n) (v : J → Space R α β)
    (h : P.toSubmodule = Submodule.span R (Set.range v)) :
    (mapPlane φ P).toSubmodule = Submodule.span S (Set.range (mapAmbient φ ∘ v)) := by
  have ext := mapPlane_extends φ P
  rw [h] at ext
  exact Eq.trans (Eq.symm ext) (columns_extends φ v)

theorem Presents.map (h : Presents x T) (φ : R →+* S) :
    Presents (φ ∘ x) (mapTotal φ T) := by
  constructor
  · rw [solutionColumns_map]
    exact map_span φ _ _ h.sol
  · intro i
    rw [lineColumns_map]
    exact map_span φ _ _ (h.line i)
  · intro i
    rw [inputColumns_map]
    exact map_span φ _ _ (h.inp i)

end Schubert.Parametric
