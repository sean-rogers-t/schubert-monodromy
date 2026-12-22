module

public import Schubert.ClosedIncidence
public import Schubert.BasedScheme

@[expose] public section

/-! # From individual Grassmannians to the finite-open comparison

The only representability data in this file concern single Grassmannians.
No marked incidence variety, map, properness or finite neighborhood is supplied.
The final theorem still starts with a generic divisor in moving coordinates.
-/

noncomputable section
namespace Schubert.Global.GrassModels
open AlgebraicGeometry CategoryTheory Module FrameMap FrameInputs Intrinsic Augmented MvPolynomial
open GrassIncidence Descent

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] (D : GrassModels α β)

section
variable [Finite ι] (c : ι → ℕ)

/-- The map constructed from the functor is the actual first projection
after the closed immersion. -/
theorem proj_eq : (D.model c).proj = D.inclusion c ≫ Limits.prod.fst := by
  symm
  apply (D.model c).proj_unique
  intro R x
  exact (congrArg (D.baseEquiv c R)
    (Category.assoc (show Spec R ⟶ D.marked c from x) (D.inclusion c) Limits.prod.fst).symm).trans
    (congrArg Prod.fst (D.marked_eq c R x)).symm

/-- On a nonzero ambient space the maximal finite open for the marked
scheme is detected by solutions and line intersections over the algebraic closure. -/
theorem finite_open_comparison (dim : 0 < Fintype.card α + Fintype.card β) :
    IsProper (D.model c).proj ∧
    IsFinite ((D.model c).proj ∣_ (D.model c).finiteLocus) ∧
    (∀ U : (D.model c).Y.Opens, IsFinite ((D.model c).proj ∣_ U) ↔
      U ≤ (D.model c).finiteLocus) ∧
    ∀ (K : Type u) [Field K] (B : Inputs K α β c),
      ((D.baseEquiv c ↧K).symm B) (IsLocalRing.closedPoint K) ∈ (D.model c).finiteLocus ↔
        let P := underlying (mapInputs (algebraMap K (AlgebraicClosure K)) B)
        Finite (Solutions (Fintype.card α) P) ∧
        ∀ H : Solutions (Fintype.card α) P, ∀ i,
          finrank (AlgebraicClosure K) (H.val ⊓ P i : Submodule _ _) = 1 :=
  ⟨(D.model c).proper,(D.model c).finite_on_locus,(D.model c).maximal,
    fun _ _ => (D.model c).finite_iff_lines dim⟩

/-- In particular this applies to extension to a ground field and to
pullback along a frame parameter space. -/
theorem finite_open_base_change {Z : Scheme.{u}} (g : Z ⟶ (D.model c).Y) :
    letI := (D.model c).proper
    ProperOpen.finiteOpen (Limits.pullback.snd (D.model c).proj g) =
      g ⁻¹ᵁ (D.model c).finiteLocus := by
  let _ := (D.model c).proper
  exact ProperOpen.finiteOpen_pullback _ _

end

/-- The ranks in the local comparison are those of the global target. -/
theorem co_ranks (K α β : Type u) [Field K] [Fintype α] [Fintype β] (a : ι → ℕ) :
    (fun i => Fintype.card (Co K α β (fun j => Fintype.card β - a j) i)) =
      Model.inputRanks α β a := by
  funext i
  simp only [Co,Fintype.card_fin,finrank_prod,finrank_self,finrank_pi,Model.inputRanks]

variable [Fintype ι] {a : ι → ℕ} {k : Type*} [Field k] {K : Type u} [Field K] [Algebra k K]
  [CharZero K] [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq (TgtIdx α β a)]

/-- Exact order two on an unframed local chart, and uniqueness of the
critical solution over every extension field, at a generic framed
Jacobian divisor point whose image lies in the maximal finite open. -/
theorem ramification_on_finite_open (z : SFrame K α β a)
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (e : (ι × β) ≃ Out α β ι a) (dim : 0 < Fintype.card α + Fintype.card β)
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (prime : Derivative.GenericDivisor k (entries z))
    (critical : aeval (entries z) (jacobian k (Extra α β a) e) = 0)
    (hy : ((D.baseEquiv (Model.inputRanks α β a) ↧K).symm (inputPoints (forget z) inj))
      (IsLocalRing.closedPoint K) ∈ (D.model (Model.inputRanks α β a)).finiteLocus) :
    Model.LinePoint z ∧
    (∃ s : Splittings K α β (fun i => Fintype.card β - a i)
      (Co K α β (fun i => Fintype.card β - a i)),
      Normalized s (forget z) ∧ OpenTail z.1.1 (forget z) ∧ Ramification s z) ∧
    ∀ (E : Type*) [Field E] [Algebra K E], ∃! H : SolutionsGr E α β,
      Critical (d := fun i => Fintype.card β - a i) H
        (mapInputs (algebraMap K E) (inputPoints (forget z) inj)) := by
  have h := (D.model (Model.inputRanks α β a)).survives z inj e dim pos sizes total
    prime critical hy
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have lines := Model.linePoint_of_finite z dim inj
    (((D.model (Model.inputRanks α β a)).finite_inputs_iff _).mp hy)
  refine ⟨lines,exists_ramified_chart h,?_⟩
  intro E _ _
  have eq : mapInputs (algebraMap K E) (inputPoints (forget z) inj) =
      inputPoints (mapTarget E (forget z)) (extended_frames h) :=
    funext fun i => Module.Grassmannian.ext
      (congrFun (input_extension (E := E) (forget z) inj) i)
  rw [eq]
  exact one_critical h E

end Schubert.Global.GrassModels
