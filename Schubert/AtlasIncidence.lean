module

public import Schubert.AtlasGrassmannian
public import Schubert.UnmarkedScheme

@[expose] public section

/-! # Global incidence without a representability hypothesis

Specialize the marked projection, finite open and comparison to the
schemes actually built from the quotient graph charts. No models are
assumed in any statement of this file.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Global

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β]

section
variable [Finite ι] (α β) (c : ι → ℕ)

abbrev incidenceModel : Model α β c := (grassModels α β).model c
abbrev incidence := (incidenceModel α β c).proj
abbrev finiteOpen := (incidenceModel α β c).finiteLocus
abbrev forgetLines := (grassModels α β).unmark c

theorem projection :
    IsClosedImmersion ((grassModels α β).inclusion c) ∧
    incidence α β c = (grassModels α β).inclusion c ≫ prod.fst ∧
    IsProper (incidence α β c) :=
  ⟨inferInstance,(grassModels α β).proj_eq c,(incidenceModel α β c).proper⟩

theorem finite_open (dim : 0 < Fintype.card α + Fintype.card β) :
    IsFinite (incidence α β c ∣_ finiteOpen α β c) ∧
    (∀ U : (incidenceModel α β c).Y.Opens,
      IsFinite (incidence α β c ∣_ U) ↔ U ≤ finiteOpen α β c) ∧
    ∀ (K : Type u) [Field K] (B : Inputs K α β c),
      (((incidenceModel α β c).target ↧K).symm B) (IsLocalRing.closedPoint K) ∈
        finiteOpen α β c ↔
        let P := underlying (mapInputs (algebraMap K (AlgebraicClosure K)) B)
        Finite (Solutions (Fintype.card α) P) ∧
        ∀ H : Solutions (Fintype.card α) P, ∀ i,
          finrank (AlgebraicClosure K) (H.val ⊓ P i : Submodule _ _) = 1 :=
  ((grassModels α β).finite_open_comparison c dim).2

theorem finite_base_change {T : Scheme.{u}} (g : T ⟶ (incidenceModel α β c).Y) :
    letI := (incidenceModel α β c).proper
    ProperOpen.finiteOpen (pullback.snd (incidence α β c) g) = g ⁻¹ᵁ finiteOpen α β c :=
  (grassModels α β).finite_open_base_change c g

/-- All scheme tests, including tests with nilpotents. -/
theorem unmarked (dim : 0 < Fintype.card α + Fintype.card β) :
    IsClosedImmersion (forgetLines α β c) ∧
    forgetLines α β c ≫ prod.fst = (incidence α β c ∣_ finiteOpen α β c) ∧
    IsFinite (forgetLines α β c ≫ prod.fst) ∧
    ∀ (T : Scheme.{u}) (y : T ⟶ (grassModels α β).ambientOpen c),
      (∃! z, z ≫ forgetLines α β c = y) ↔ (grassModels α β).unmarkedCondition c y :=
  (grassModels α β).unmarked_comparison dim c

end

open FrameMap FrameInputs Intrinsic Augmented MvPolynomial GrassIncidence Descent
variable [Fintype ι] {a : ι → ℕ} {k : Type*} [Field k] {K : Type u} [Field K] [Algebra k K]
  [CharZero K] [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq (TgtIdx α β a)]

/-- The ramification calculation at a qualifying moving divisor point.
The existence and coverage of these points are separate questions. -/
theorem ramification (z : SFrame K α β a)
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (e : (ι × β) ≃ Out α β ι a) (dim : 0 < Fintype.card α + Fintype.card β)
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (prime : Derivative.GenericDivisor k (entries z))
    (critical : aeval (entries z) (jacobian k (Extra α β a) e) = 0)
    (hy : (((incidenceModel α β (Model.inputRanks α β a)).target ↧K).symm
        (inputPoints (forget z) inj)) (IsLocalRing.closedPoint K) ∈
        finiteOpen α β (Model.inputRanks α β a)) :
    Model.LinePoint z ∧
    (∃ s : Splittings K α β (fun i => Fintype.card β - a i)
      (Co K α β (fun i => Fintype.card β - a i)),
      Normalized s (forget z) ∧ OpenTail z.1.1 (forget z) ∧ Ramification s z) ∧
    ∀ (E : Type*) [Field E] [Algebra K E], ∃! H : SolutionsGr E α β,
      Critical (d := fun i => Fintype.card β - a i) H
        (mapInputs (algebraMap K E) (inputPoints (forget z) inj)) :=
  (grassModels α β).ramification_on_finite_open z inj e dim pos sizes total prime critical hy

end Schubert.Atlas
