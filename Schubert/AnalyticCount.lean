module

public import Schubert.AnalyticFrames
public import Schubert.BranchClassification

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable {K : Type} [Field K] [CharZero K]

abbrev Fiber (y : Base K α β a) := {x : Source K α β a // projection K α β a x = y}

def fiberEquiv (y : Base K α β a) :
    Fiber y ≃ {z : SFrame K α β a // forget z = y.val} where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun z := ⟨⟨z.val,by change AlgebraicIndependent ℚ (tEquiv (a:=a) (forget z.val))
                         rw [z.property]; exact y.property⟩,Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total

def actual (y : Base K α β a) :
    Fiber y ≃ Solutions (Fintype.card α) (planes y.val) :=
  (fiberEquiv y).trans (generic_framed_equiv hk hm cap total y.val y.property)

omit [CharZero K] in
theorem count_planes (k : Type) [Field k] [CharZero k] [Algebra k K] [IsAlgClosed K]
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    Finite (Solutions (Fintype.card α) (planes y)) ∧
    Nat.card (Solutions (Fintype.card α) (planes y)) = Divisorial.sheetCount k α β a hk := by
  obtain ⟨_,_,_,_,_,_,C,eq,_⟩ := Sheets.generic_residue k hk hm cap total
  obtain ⟨φ,p⟩ := Relative.factor_tuple k _ hy
  let : Algebra (Sheets.Input k α β a) K := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Sheets.Input k α β a) K := IsScalarTower.of_algHom φ
  have e : mapTarget K (Relative.genericFrame k α β a) = y := by
    apply (tEquiv (a:=a)).injective
    rw [Elimination.target_extension,Relative.genericFrame,LinearEquiv.apply_symm_apply]
    exact funext p
  rw [← e]
  exact ⟨C.finite K,(C.card K).trans eq.symm⟩

theorem count [IsAlgClosed K] (y : Base K α β a) :
    Finite (Fiber y) ∧ Nat.card (Fiber y) = Divisorial.sheetCount ℚ α β a hk := by
  obtain ⟨fin,h⟩ := count_planes hk hm cap total ℚ y.val y.property
  let u := actual hk hm cap total y
  exact ⟨Finite.of_injective u u.injective,(Nat.card_congr u).trans h⟩

end Schubert.Analytic
