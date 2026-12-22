module

public import Schubert.UnframedBranchCount
public import Schubert.UnframedBranchResidue

@[expose] public section

/-!
# The residue field of an unframed generic branch point

This is a statement on the **target scheme** over the original field.
In characteristic zero, a surviving generic framed source gives an
unframed target point whose residue field is a rational function field
in exactly the product dimension minus one variables.
-/

noncomputable section
namespace Schubert.BranchChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FrameMap Intrinsic Relative Global Augmented

universe u
variable {k K α β ι : Type u} [Field k] [Field K] [Algebra k K] [CharZero K]
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- The function field of the branch image in the product of Grassmannians
is rational over k, with one generator fewer than the dimension of the target. -/
theorem residue_rational (h : Survives k e z) :
    let B := inputPoints (forget z) (frame_inj _ h.marks (tail_inj h))
    let b := input k (a:=a) B (IsLocalRing.closedPoint K)
    letI := coeffAlgebra prod.fst b
    ∃ I : Type u, Finite I ∧ Nat.card I + 1 = inputDimension α β a ∧
      Nonempty (FractionRing (MvPolynomial I k) ≃ₐ[k] (Base k α β a).residueField b) := by
  let B := inputPoints (forget z) (frame_inj _ h.marks (tail_inj h))
  let b := input k (a:=a) B (IsLocalRing.closedPoint K)
  let := coeffAlgebra prod.fst b
  obtain ⟨p,q,w,j,_,free,ind,eq,_⟩ := rational h
  refine ⟨Remaining p q j,inferInstance,parameter_count h.positive_sizes.1 h.sizes h.total free,?_⟩
  obtain ⟨φ⟩ := input_residue_equiv (k:=k) (a:=a) B
  change inputField k B = _ at eq
  rw [eq] at φ
  exact ⟨ind.aevalEquivField.trans φ.symm⟩

end Schubert.BranchChart
