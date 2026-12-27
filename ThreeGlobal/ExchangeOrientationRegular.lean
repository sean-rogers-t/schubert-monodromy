module

public import ThreeGlobal.ExchangeOrientationTransfer
public import ThreeGlobal.ExchangeOrientationChart

/-!
# Transporting the regular alternative

A pointed chart with no new algebraic scalars has the same property
at any equally generic tuple, even in an unrelated field. In contrast
to absolute primality, equality of the *unmarked* relations alone
would not suffice.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block MvPolynomial

variable {K L E S I ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]

namespace CutField

/-- No new scalars algebraic over the unmarked entries. -/
def RegularOver (K : Type) [Field K] [Algebra K L] (x : I → L) (a : S → L) : Prop :=
  ∀ z ∈ coordField K a, IsAlgebraic (coordField K x) z → z ∈ coordField K x

theorem transfer_regular [Finite S] {a : S → L} {c : S → E} {x : I → L} {w : I → E}
    (u : I → MvPolynomial S K)
    (ha : AlgebraicIndependent K a) (hc : AlgebraicIndependent K c)
    (hx : AlgebraicIndependent K x) (hw : AlgebraicIndependent K w)
    (ea : aeval a ∘ u = x) (ec : aeval c ∘ u = w)
    (reg : RegularOver K x a) : RegularOver K w c := by
  obtain ⟨F,_,_,_,i,j,_⟩ := common_overfield K L E
  obtain ⟨σ,hσ⟩ := match_parameters (ha.map (f := i) i.injective.injOn)
    (hc.map (f := j) j.injective.injOn)
  let k := σ.toAlgHom.comp i
  have ac : k ∘ a = j ∘ c := funext hσ
  have xw : k ∘ x = j ∘ w := by
    rw [← ea,← ec,← Function.comp_assoc,← Function.comp_assoc (f := j)]
    exact congrArg (· ∘ u) (show k ∘ aeval a = j ∘ aeval c by
      funext p
      refine (comp_aeval_apply a k p).trans (Eq.trans ?_ (comp_aeval_apply c j p).symm)
      change aeval (k ∘ a) p = aeval (j ∘ c) p
      rw [ac])
  have af : (coordField K a).map k = (coordField K c).map j := by
    rw [coordField,coordField,IntermediateField.adjoin_map,IntermediateField.adjoin_map,
      ← Set.range_comp,← Set.range_comp,ac]
  have xf : (coordField K x).map k = (coordField K w).map j := by
    rw [coordField,coordField,IntermediateField.adjoin_map,IntermediateField.adjoin_map,
      ← Set.range_comp,← Set.range_comp,xw]
  intro z hz alg
  obtain ⟨t,ht,eq⟩ := (IntermediateField.mem_map (coordField K a) (f := k)).mp (by
    rw [af]; exact ((coordField K c).map_mem_map j).mpr hz)
  have alg' : IsAlgebraic (coordField K x) t := by
    rw [coordField,IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hn
    have free := ((hx.option_iff_transcendental t).mpr hn).map (f := k) k.injective.injOn
    have e : k ∘ (fun v : Option I => v.elim t x) = j ∘ (fun v : Option I => v.elim z w) := by
      funext v
      cases v with
      | none => exact eq
      | some m => exact congrFun xw m
    rw [e] at free
    exact ((hw.option_iff_transcendental z).mp (AlgebraicIndependent.of_comp j free))
      (IntermediateField.isAlgebraic_adjoin_iff.mp alg)
  rw [← (coordField K w).map_mem_map j,← xf,← eq,IntermediateField.map_mem_map]
  exact reg t ht alg'

end CutField

theorem CutRegular.regular_over [Fintype ι] [CharZero K] [IsAlgClosed L]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    {M : Family d L} {N : Family d E} {A : Subspaces d L}
    (s : CutRegular K M A) (a : Block.Chart K d r) {x : a.Slot → L} {y : a.Slot → E}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y)
    (fm : AlgebraicIndependent K (values M)) (fn : AlgebraicIndependent K (values N))
    (hm : a.outer x = M) (hn : a.outer y = N)
    (ha : ∀ v, (a.gauge v).plane (a.gr x v) = A v) :
    CutField.RegularOver K (values N) y :=
  CutField.transfer_regular a.polynomials hx hy fm fn
    ((a.eval_outer x).trans (congrArg values hm)) ((a.eval_outer y).trans (congrArg values hn))
    (fun _ hz => s.chart_scalar a hm ha hz)

end ThreePlane.Exchange
