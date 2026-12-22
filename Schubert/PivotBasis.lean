module

public import Schubert.PivotChart

@[expose] public section

/-! # Pivot generators are a basis, and charts cover fields -/

noncomputable section
namespace Schubert.Atlas
open Schubert.Descent Module LocalizedModule

variable {R K α β : Type*} [CommRing R] [Field K]
  [Fintype α] [Fintype β] {n : ℕ}

attribute [local instance] Module.free_of_flat_of_isLocalRing

/-- The local maximal-ideal argument for generators of projective modules
of constant rank, following Mathlib.RingTheory.Flat.LocallyFree. -/
theorem chart_bijective (p : Fin n → α ⊕ β) (P : Plane R α β n) (h : IsChart p P) :
    Function.Bijective ((Pi.basisFun R (Fin n)).constr R
      (fun i => P.toSubmodule.mkQ (std R α β (p i)))) := by
  let F := (Pi.basisFun R (Fin n)).constr R
    (fun i => P.toSubmodule.mkQ (std R α β (p i)))
  have sur : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← show Submodule.span R (Set.range fun i =>
      P.toSubmodule.mkQ (std R α β (p i))) = ⊤ from h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Basis.constr_basis _ _ _ i⟩
  apply bijective_of_localized_maximal F
  intro m hm
  have q : rankAtStalk (R:=R) (Fin n → R) ⟨m,inferInstance⟩ =
      rankAtStalk (R:=R) (_ ⧸ P.toSubmodule) ⟨m,inferInstance⟩ := by
    have := (⟨m,inferInstance⟩ : PrimeSpectrum R).nontrivial
    rw [P.rankAtStalk_eq,rankAtStalk_eq_finrank_of_free,finrank_pi,Fintype.card_fin]
    rfl
  exact OrzechProperty.bijective_of_surjective_of_finrank_le (map m.primeCompl F)
    (map_surjective m.primeCompl F sur) q.le

def chartBasis (p : Fin n → α ⊕ β) (P : Plane R α β n) (h : IsChart p P) :
    Basis (Fin n) R (((α → R) × (β → R)) ⧸ P.toSubmodule) :=
  (Pi.basisFun R (Fin n)).map (LinearEquiv.ofBijective _ (chart_bijective p P h))

theorem chartBasis_apply (p : Fin n → α ⊕ β) (P : Plane R α β n) (h : IsChart p P)
    (i : Fin n) : chartBasis p P h i = P.toSubmodule.mkQ (std R α β (p i)) :=
  (Pi.basisFun R (Fin n)).constr_basis R
    (fun j => P.toSubmodule.mkQ (std R α β (p j))) i

theorem chart_field (P : Plane K α β n) : ∃ p, IsChart p P := by
  classical
  let f := fun i => P.toSubmodule.mkQ (std K α β i)
  obtain ⟨κ,a,ha,eq,li⟩ := exists_linearIndependent' K f
  have sp : Submodule.span K (Set.range (f ∘ a)) = ⊤ := by
    rw [eq, show Set.range f = P.toSubmodule.mkQ '' (Set.range (std K α β)) from
      (Set.range_comp _ _), ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      Submodule.range_mkQ]
  let B := Basis.mk li sp.ge
  let _ := Fintype.ofInjective a ha
  have rank := P.rankAtStalk_eq ⟨⊥,inferInstance⟩
  rw [rankAtStalk_eq_finrank_of_free] at rank
  have card : Fintype.card κ = n := (finrank_eq_card_basis B).symm.trans rank
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨a ∘ e,?_⟩
  change Submodule.span K (Set.range ((f ∘ a) ∘ e)) = ⊤
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ,sp]

end Schubert.Atlas
