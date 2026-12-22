module

public import Schubert.SheetsUnframed

@[expose] public section

/-!
# The permutation action over the generic point of the input scheme

The field is the residue field of the actual generic point, and
the inputs are read off from its canonical morphism. The number of
geometric solutions is the degree of the moving-frame field extension.
-/

noncomputable section
namespace Schubert.Sheets
open Intrinsic Global Descent FrameMap AlgebraicGeometry Relative
open CategoryTheory hiding forget

universe u

variable (k : Type u) [Field k] {α β ι : Type u}
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def residueInputs (b : Base k α β a) :
    Inputs ((Base k α β a).residueField b) α β (Model.inputRanks α β a) :=
  (problem α β a).target _ ((Base k α β a).fromSpecResidueField b ≫ down k α β a)

theorem residue_inputs_map (F : Type u) [Field F] [Algebra k F]
    (A : Inputs F α β (Model.inputRanks α β a)) :
    let b := input k (a:=a) A (IsLocalRing.closedPoint F)
    ∃ _ : Algebra ((Base k α β a).residueField b) F,
      mapInputs (algebraMap ((Base k α β a).residueField b) F) (residueInputs k b) = A := by
  let x := input k (a:=a) A
  let b := x (IsLocalRing.closedPoint F)
  let j := (Base k α β a).fromSpecResidueField b
  let ψ : (Base k α β a).residueField b ⟶ ↧F :=
    Scheme.descResidueField (Scheme.stalkClosedPointTo x)
  have eq : Spec.map ψ ≫ j = x :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F _ x
  refine ⟨ψ.hom.toAlgebra,?_⟩
  change mapInputs ψ.hom ((problem α β a).target _ (j ≫ down k α β a)) = A
  rw [← Model.target_nat,← Category.assoc,eq]
  rw [show x = input k (a:=a) A from rfl,input_down,Equiv.apply_symm_apply]

theorem generic_residue [CharZero k] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    let b := genericInput k α β a hk
    let L := ((Base k α β a).residueField b).carrier
    let B := residueInputs k b
    let F := Input k α β a
    let S := Marked k α β a
    IsGenericPoint b Set.univ ∧
    Finite (Geometric B) ∧ 0 < Nat.card (Geometric B) ∧
    (∀ P Q : Geometric B, ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
      unframedAction (Nat.add_pos_left hk _) B τ P = Q) ∧
    ∃ _ : Algebra F S, ∃ _ : IsScalarTower k F S,
    ∃ C : Cover k (genericFrame k α β a) (generic_source k α β a),
      Nat.card (Geometric B) = Module.finrank F S ∧
      ∃ e : Geometric B ≃ Fiber (a:=a) (AlgebraicClosure F) (genericFrame k α β a),
        C.Compatible B e := by
  obtain ⟨_,_,C⟩ := standard k hk hm cap total
  let y := genericFrame k α β a
  let A := inputPoints y (generic_frame_injective hk _ (genericFrame_indep k))
  let B := residueInputs k (genericInput k α β a hk)
  obtain ⟨alg,desc⟩ := residue_inputs_map k (a:=a) _ A
  let : Algebra ((Base k α β a).residueField (genericInput k α β a hk)) (Input k α β a) := alg
  obtain ⟨fin,pos,count,comp,tr⟩ := C.unframed B desc
  exact ⟨genericInput_generic k hk,fin,pos,tr,inferInstance,inferInstance,C,count,comp⟩

end Schubert.Sheets
