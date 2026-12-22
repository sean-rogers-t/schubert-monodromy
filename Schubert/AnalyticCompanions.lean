module

public import Schubert.CountedFold
public import Schubert.AnalyticCount
public import Schubert.PairExistence

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

open Polynomial

theorem countable_algebraic {K E : Type} [Field K] [Field E] [Algebra K E] [Countable K] :
    {x : E | IsAlgebraic K x}.Countable := by
  have : Countable (K[X]) := AddMonoidAlgebra.coeff_injective.countable
  let J := {p : K[X] // p ≠ 0}
  let bad := fun p : J => {x : E | IsRoot (p.val.map (algebraMap K E)) x}
  have ct (p : J) : (bad p).Countable :=
    (finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr p.property)).countable
  refine (Set.countable_iUnion ct).mono ?_
  rintro x ⟨p,hp,he⟩
  exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,show eval x (p.map (algebraMap K E)) = 0 from
    by rw [eval_map]; exact he⟩

theorem enumerate_others {A : Type*} {d : ℕ} (h : 1 < d) (cnt : Nat.card A + 1 = d) (x : A) :
    Nonempty (Fin (d-2) ≃ {z : A // z ≠ x}) := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite A
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin,Fintype.card_subtype_compl (fun z => z = x),
    Fintype.card_subtype_eq,← Nat.card_eq_fintype_card]
  omega

open Augmented
variable {K E : Type} [Field K] [Field E] [CharZero K] [Algebra ℚ K] [Algebra K E]
    [DecidableEq β] [DecidableEq ι] {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem companions (h : Survives ℚ e z) (d : ℕ) (hd : 1 < d)
    (cnt : Nat.card {w : SFrame E α β a // forget w = mapTarget E (forget z)} + 1 = d) :
    ∃ U : Fin (d-2) → SFrame E α β a, Function.Injective U ∧
      (∀ i, forget (U i) = mapTarget E (forget z)) ∧
      ∀ i, Function.Bijective (differential (U i)) := by
  let A := {w : SFrame E α β a // forget w = mapTarget E (forget z)}
  let x : A := ⟨mapSource E z,map_forget E z⟩
  obtain ⟨g⟩ := enumerate_others hd cnt x
  refine ⟨fun i => (g i).val.val, fun _ _ he =>
    g.injective (Subtype.ext (Subtype.ext he)), fun i => (g i).val.property,fun i => ?_⟩
  exact FrameArc.regular_other h (g i).val.property (fun eq => (g i).property (Subtype.ext eq))

end Schubert.Analytic
