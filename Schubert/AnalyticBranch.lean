module

public import Schubert.ClosedDouble
public import Schubert.AnalyticComparison
public import Schubert.TransverseOpen
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The general branch input in the complex parameter space

The comparison map sends actual complex input tuples bijectively onto
closed points of the parameter scheme. The branch values are precisely
the nontransverse inputs in the finite locus. A nonempty Zariski open
part of this locus has exactly d−1 distinct solutions, with a single
nonregular solution whose actual fiber local algebra is the dual
numbers. Here d is the geometric sheet count. Local closedness is in
the complex topology and the assertion on density uses Zariski closure
in the parameter scheme.
-/

noncomputable section
namespace Schubert.Analytic
open AlgebraicGeometry Global Divisorial

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def spaceClosed (α β : Type) [Fintype α] [Fintype β] (a : ι → ℕ) :
    Space α β a ≃ closedPoints (Relative.Base ℂ α β a) :=
  closedInputs ℂ α β a

theorem spaceClosed_apply (B : Space α β a) :
    (spaceClosed α β a B).val = inputPoint (a:=a) B := rfl

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem branch_iff_nontransverse (B : Space α β a) :
    inputPoint (a:=a) B ∈ branchSet ℂ α β a ↔
      inputPoint (a:=a) B ∈ Relative.finiteOpen ℂ α β a ∧ ¬ Transverse (a:=a) B := by
  have tr : Transverse (a:=a) B ↔ inputPoint (a:=a) B ∈ unbranched ℂ α β a :=
    transverse_iff ℂ hk cap total B
  rw [branch_iff,tr]
  refine and_congr_right fun hf => not_congr ?_
  constructor
  · rintro ⟨V,hv,et⟩
    let f := Relative.projection ℂ α β a
    refine ⟨V ⊓ Relative.finiteOpen ℂ α β a,⟨hv,hf⟩,?_,inf_le_right⟩
    exact ProperOpen.etale_over f _ _ (ProperOpen.etale_part f)
      (fun _ hx => ProperOpen.preimage_etale f V et hx.1)
  · rintro ⟨V,hv,et,_⟩
    exact ⟨V,hv,et⟩

include hk hm pos cap total in
theorem branch_inputs (hd : 1 < sheetCount ℂ α β a hk) :
    ∃ V : (Relative.Base ℂ α β a).Opens, V ≤ Relative.finiteOpen ℂ α β a ∧
      let U := {B : Space α β a | inputPoint (a:=a) B ∈ V ∧ ¬ Transverse (a:=a) B}
      U.Nonempty ∧ IsLocallyClosed U ∧
      closure (inputPoint (a:=a) '' U) = closure (branchSet ℂ α β a) ∧
      ∀ B ∈ U, Finite (Solutions (Fintype.card α) (underlying B)) ∧
        Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount ℂ α β a hk ∧
        (∃! H : Solutions (Fintype.card α) (underlying B), ¬ Intrinsic.Regular H.val (underlying B)) ∧
        SimpleInput ℂ (a:=a) B := by
  obtain ⟨V,le,ex,cl,good⟩ := closed_double ℂ hk hm pos cap total hd
  refine ⟨V,le,?_⟩
  have eq : {B : Space α β a | inputPoint (a:=a) B ∈ V ∧ ¬ Transverse (a:=a) B} =
      inputPoint (a:=a) ⁻¹' (branchSet ℂ α β a ∩ (V : Set _)) := by
    ext B
    change (_ ∧ _) ↔ inputPoint (a:=a) B ∈ branchSet ℂ α β a ∧ _
    rw [branch_iff_nontransverse hk cap total]
    exact ⟨fun h => ⟨⟨le h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  dsimp only
  rw [eq]
  refine ⟨ex,((branch_locally_closed ℂ α β a).inter V.isOpen.isLocallyClosed).preimage
    continuous_inputPoint,cl,?_⟩
  intro B hb
  obtain ⟨simpB,num⟩ := good B hb
  exact ⟨simpB.1,num,simpB.unique ℂ,simpB⟩

end Schubert.Analytic
