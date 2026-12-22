module

public import Schubert.FieldLine
public import Schubert.StackedDet
public import Schubert.ClosedForget
public import Schubert.LocalClosed

@[expose] public section

/-! # Scheme-theoretic comparison on the finite open

The marked scheme maps by a closed immersion to the product of the
finite open with the solution Grassmannian. Its closed subfunctor is
detected by unmarked determinant equations on all local rings. This
includes local rings with nilpotents and arbitrary residue fields.
-/

noncomputable section
namespace Schubert.Global
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Descent IsLocalRing

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ}
  (pos : 0 < Fintype.card α + Fintype.card β)

include pos in
theorem det_iff_marks {R : Type u} [CommRing R] [IsLocalRing R]
    (B : Inputs R α β c) (H : Plane R α β (Fintype.card β))
    (fin : FiniteGeometric (mapInputs (residue R) B)) :
    (∀ i, Determinantal H (B i)) ↔ Nonempty (ChoiceOfLines B H) := by
  let ρ := residue R
  have loc : ∀ r, ρ r ≠ 0 → IsUnit r := fun r => (residue_ne_zero_iff_isUnit r).mp
  constructor
  · intro det
    let P := mapInputs ρ B
    let N := mapPlane ρ H
    have meets : ∀ i, Meets N.toSubmodule (P i).toSubmodule :=
      fun i => det_meets ρ loc residue_surjective _ _ (det i)
    let sol : Solutions (Fintype.card α) (underlying P) :=
      ⟨N.toSubmodule,solution_dim N,meets⟩
    let p := (fieldEquiv P pos).symm ⟨sol,Classical.choice (marks_nonempty sol)⟩
    have lines (i : ι) : finrank (ResidueField R) (N.toSubmodule ⊓
        (P i).toSubmodule : Submodule _ _) = 1 := by
      have he := field_line pos (⟨P,p⟩ : Total (ResidueField R) α β c) fin i
      exact (congrArg (fun U : Submodule (ResidueField R) (Space (ResidueField R) α β) =>
        finrank (ResidueField R) U) he.symm).trans (line_dim pos _)
    choose L h using fun i => line_of_det ρ loc residue_surjective _ _ (det i) (lines i)
    exact ⟨fun i => ⟨L i,(h i).le⟩⟩
  · rintro ⟨L⟩ i
    exact det_of_line ρ loc pos H (B i) (L i).val (L i).property

namespace GrassModels
variable [Finite ι] (D : GrassModels α β) (c : ι → ℕ)

/-- Forget just the lines, retaining the solution plane and the inputs. -/
abbrev unmark := forgetToProd (D.model c).proj (D.solutionMap c) (D.model c).finiteLocus

include pos in
theorem unmark_closed : IsClosedImmersion (D.unmark c) := by
  have := D.separated (Fintype.card β)
  have := (D.model c).proper
  apply isClosedImmersion_forgetToProd
  intro R x y hx hb hn
  have hy : Set.range (y ≫ (D.model c).proj) ⊆ (D.model c).finiteLocus := hb ▸ hx
  let M := D.model c
  have b : (M.source R x).1 = (M.source R y).1 := by
    change project (M.source R x) = project (M.source R y)
    rw [← M.proj_apply,← M.proj_apply,hb]
  have a : (M.source R x).2.1 = (M.source R y).2.1 := by
    exact (D.solutionMap_apply c R x).symm.trans
      ((congrArg (D.points _ R) hn).trans (D.solutionMap_apply c R y))
  apply (M.source R).injective
  apply total_ext b a
  intro i
  apply Grassmannian.ext
  rw [line_eq_intersection_global pos _ _ _ ((M.source R x).2.2 i).property
        (M.lines_at_fields pos x hx i),
      line_eq_intersection_global pos _ _ _ ((M.source R y).2.2 i).property
        (M.lines_at_fields pos y hy i), a,congrFun b i]

abbrev ambientOpen := (D.model c).finiteLocus.toScheme ⨯ D.G (Fintype.card β)

/-- The condition uses only the retained planes. -/
def unmarkedEquations {R : CommRingCat.{u}} (p : Spec R ⟶ D.ambientOpen c) : Prop :=
  ∀ i, Determinantal (D.points _ R (p ≫ prod.snd))
    ((D.model c).target R (p ≫ prod.fst ≫ (D.model c).finiteLocus.ι) i)

include pos in
theorem local_unmark_iff {R : CommRingCat.{u}} [IsLocalRing R]
    (p : Spec R ⟶ D.ambientOpen c) :
    (∃ z, z ≫ D.unmark c = p) ↔ D.unmarkedEquations c p := by
  let M := D.model c
  let a := p ≫ prod.fst
  let b := p ≫ prod.snd
  let y := a ≫ M.finiteLocus.ι
  let H := D.points (Fintype.card β) R b
  have h : FiniteGeometric (mapInputs (residue R) (M.target R y)) := by
    let φ := CommRingCat.ofHom (residue R)
    have m : (Spec.map φ ≫ y) (closedPoint (ResidueField R)) ∈ M.finiteLocus :=
      (a (Spec.map φ (closedPoint (ResidueField R)))).property
    have q := (M.finite_iff _).mp m
    rw [M.target_nat] at q
    exact q
  change _ ↔ ∀ i, Determinantal H (M.target R y i)
  rw [det_iff_marks pos _ _ h]
  have eq : p = prod.lift a b := (prod.hom_ext (prod.lift_fst a b) (prod.lift_snd a b)).symm
  conv => lhs; rw [eq,lift_forgetToProd_iff]
  constructor
  · rintro ⟨x,hx,hg⟩
    have e₁ : M.target R y = (M.source R x).1 :=
      (congrArg (M.target R) hx.symm).trans (M.proj_apply R x)
    have e₂ : H = (M.source R x).2.1 :=
      (congrArg (D.points _ R) hg.symm).trans (D.solutionMap_apply c R x)
    rw [e₁,e₂]
    exact ⟨(M.source R x).2.2⟩
  · rintro ⟨L⟩
    obtain ⟨x,hx⟩ := (M.source R).surjective ⟨M.target R y,H,L⟩
    refine ⟨x,(M.target R).injective ?_,(D.points _ R).injective ?_⟩
    · exact (M.proj_apply R x).trans (congrArg Sigma.fst hx)
    · exact (D.solutionMap_apply c R x).trans (congrArg (fun p => p.2.1) hx)

/-- Unmarked incidence on an arbitrary test scheme. All local-ring tests
are used, including nonreduced ones. -/
def unmarkedCondition {T : Scheme.{u}} (y : T ⟶ D.ambientOpen c) : Prop :=
  ∀ (S : CommRingCat.{u}) [IsLocalRing S] (s : Spec S ⟶ T),
    D.unmarkedEquations c (s ≫ y)

include pos in
theorem unmark_iff {T : Scheme.{u}} (y : T ⟶ D.ambientOpen c) :
    (∃ z, z ≫ D.unmark c = y) ↔ D.unmarkedCondition c y := by
  have := D.unmark_closed pos c
  rw [lift_closed_local_scheme_iff]
  exact ⟨fun h S _ s => (D.local_unmark_iff pos c _).mp (h S s),
    fun h S _ s => (D.local_unmark_iff pos c _).mpr (h S s)⟩

include pos in
/-- Over the maximal marked finite open the projection retaining H is a
closed immersion representing unmarked incidence, on arbitrary schemes. -/
theorem unmarked_comparison :
    IsClosedImmersion (D.unmark c) ∧
    D.unmark c ≫ prod.fst = ((D.model c).proj ∣_ (D.model c).finiteLocus) ∧
    IsFinite (D.unmark c ≫ prod.fst) ∧
    ∀ (T : Scheme.{u}) (y : T ⟶ D.ambientOpen c),
      (∃! z, z ≫ D.unmark c = y) ↔ D.unmarkedCondition c y := by
  have := D.unmark_closed pos c
  refine ⟨this,forgetToProd_fst _ _ _,?_,?_⟩
  · rw [forgetToProd_fst]
    exact (D.model c).finite_on_locus
  · intro T y
    rw [← D.unmark_iff pos c y]
    exact ⟨ExistsUnique.exists,fun ⟨x,hx⟩ =>
      ⟨x,hx,fun z hz => (cancel_mono (D.unmark c)).mp (hz.trans hx.symm)⟩⟩

include pos in
theorem iso_unmarked {W : Scheme.{u}} (j : W ⟶ D.ambientOpen c) [IsClosedImmersion j]
    (eqs : ∀ (S : CommRingCat.{u}) [IsLocalRing S] (x : Spec S ⟶ D.ambientOpen c),
      (∃ w, w ≫ j = x) ↔ D.unmarkedEquations c x) :
    ∃ e : ((D.model c).proj ⁻¹ᵁ (D.model c).finiteLocus).toScheme ≅ W,
      e.hom ≫ j = D.unmark c ∧
      e.hom ≫ j ≫ prod.fst = ((D.model c).proj ∣_ (D.model c).finiteLocus) := by
  have := D.unmark_closed pos c
  obtain ⟨e,he⟩ := iso_of_closed_local_iff (D.unmark c) j
    (fun S _ x => (D.local_unmark_iff pos c x).trans (eqs S x).symm)
  exact ⟨e,he,by rw [← Category.assoc,he,forgetToProd_fst]⟩

end GrassModels
end Schubert.Global
