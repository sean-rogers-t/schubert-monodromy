module

public import Schubert.DenseFrameRank
public import Schubert.DenseFrameLift
public import Schubert.AtlasIncidence

@[expose] public section

/-! # The image of the actual marked projection at independent frames

Algebraic closure is used to find a graph in the moving chart. Its
underlying solution is marked and lifted to the representing scheme.
Taking the closed point downstairs proves membership in the topological
image of the projection over the original field point.
-/

noncomputable section
namespace Schubert
open CategoryTheory AlgebraicGeometry Global FrameMap FrameInputs Intrinsic
universe u
variable {α β ι K : Type u} [Fintype α] [Fintype β] [Field K]
    {k : Type*} [Field k] [Algebra k K] {a c : ι → ℕ}

namespace Global.Model

/-- Lift an unmarked geometric solution all the way to the scheme. -/
theorem geometric_lift_of_solution (D : Model α β c)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (B : Inputs K α β c)
    (H : Solutions (Fintype.card α)
      (underlying (mapInputs (algebraMap K (AlgebraicClosure K)) B))) :
    ∃ x : Spec ↧(AlgebraicClosure K) ⟶ D.X,
      x ≫ D.proj = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
        (D.target ↧K).symm B := by
  let y := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    (D.target ↧K).symm B
  have p : Nonempty (Fiber (D.target _ y)) := by
    dsimp only [y]
    rw [D.target_nat, Equiv.apply_symm_apply]
    exact ⟨(fieldEquiv _ dim).symm ⟨H,Classical.choice (marks_nonempty H)⟩⟩
  obtain ⟨q⟩ := p
  exact ⟨((D.liftsEquiv y).symm q).val,((D.liftsEquiv y).symm q).property⟩

/-- The same solution places the original base point in the projection image. -/
theorem mem_range_of_solution (D : Model α β c)
    (dim : 0 < Fintype.card α + Fintype.card β) (B : Inputs K α β c)
    (H : Solutions (Fintype.card α)
      (underlying (mapInputs (algebraMap K (AlgebraicClosure K)) B))) :
    ((D.target ↧K).symm B) (IsLocalRing.closedPoint K) ∈ Set.range D.proj := by
  obtain ⟨x,hx⟩ := D.geometric_lift_of_solution dim B H
  let p := IsLocalRing.closedPoint (AlgebraicClosure K)
  refine ⟨x p,?_⟩
  have eq : Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) p =
      IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
  change (x ≫ D.proj) p = _
  rw [hx]
  exact congrArg ((D.target ↧K).symm B) eq

end Global.Model

variable [Fintype ι] [CharZero K]

/-- Every independent frame has a geometric solution. -/
theorem FrameMap.generic_solution
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    Nonempty (Solutions (Fintype.card α)
      (underlying (mapInputs (algebraMap K (AlgebraicClosure K))
        (inputPoints y (generic_frame_injective hk y hy))))) := by
  rw [input_extension]
  obtain ⟨w,hw⟩ := exists_generic_lift hk hm cap total y hy
  have h := independent_mapTarget (AlgebraicClosure K) y hy
  exact ⟨framedSolution _ (generic_frame_injective hk _ h) ⟨w,hw⟩⟩

/-- Image membership is proved without any finite-open assumption. -/
theorem Atlas.generic_mem_range
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    (((incidenceModel α β (Model.inputRanks α β a)).target ↧K).symm
      (inputPoints y (generic_frame_injective hk y hy))) (IsLocalRing.closedPoint K) ∈
       Set.range (incidence α β (Model.inputRanks α β a)) := by
  obtain ⟨H⟩ := generic_solution hk hm cap total y hy
  exact Model.mem_range_of_solution _ (by omega) _ H

end Schubert
