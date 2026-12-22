module

public import Schubert.GenericPivot
public import Schubert.GenericRegular
public import Schubert.WitnessLocal

@[expose] public section

/-!
# A uniform frame chart and unique lifting over independent targets

The fixed chart gives all sheets. This makes the known nilpotent lifting
theorem applicable to every field-valued point of the marked scheme
over an independent input, with no remaining chart hypotheses.
-/

noncomputable section
namespace Schubert
open Module FrameMap FrameInputs Intrinsic Global Reindex

namespace FrameMap
variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- Forgetting the frame coordinates gives a bijection from the fiber
in one prescribed chart to the entire solution set. -/
theorem generic_framed_bijective
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    Function.Bijective (framedSolution y (generic_frame_injective hk y hy)) := by
  constructor
  · apply framedSolution_injective
    exact fun H => (generic_regular hk hm cap total y hy H).2
  · intro H
    obtain ⟨m⟩ := marks_nonempty H
    obtain ⟨z,h⟩ := generic_presents cap total y hy ⟨H,m⟩
    refine ⟨⟨z,h.1⟩,Subtype.ext ?_⟩
    have eq := h.2.1
    rw [rows_refl,Submodule.map_id] at eq
    exact eq.symm

/-- This explicit equivalence gives the comparison of sets of sheets. -/
def generic_framed_equiv
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    {z : SFrame K α β a // forget z = y} ≃ Solutions (Fintype.card α) (planes y) :=
  Equiv.ofBijective _ (generic_framed_bijective hk hm cap total y hy)

end FrameMap

namespace Witness
open AlgebraicGeometry CategoryTheory GrassIncidence

universe u
variable {k : Type*} {K α β ι : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- All field points over the given independent target satisfy unique
lifting against nilpotent augmented thickenings of their field. -/
theorem generic_lifting_tests
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : D.target _ (x ≫ D.proj) = inputPoints y (generic_frame_injective hk y hy)) :
    LiftsAt D.proj x ∧ LocalLiftsAt D.proj x := by
  let M := D.source ↧K x
  have base : M.1 = inputPoints y (generic_frame_injective hk y hy) := by
    rw [D.proj_apply] at hx
    exact hx
  have dim : 0 < Fintype.card α + Fintype.card β := by omega
  have meets : ∀ i, Meets M.2.1.toSubmodule (planes y i) := by
    have hs : ∀ i, Meets M.2.1.toSubmodule (M.1 i).toSubmodule :=
      solution_meets dim M.2
    simp only [base] at hs
    exact hs
  let P : Solutions (Fintype.card α) (planes y) :=
    ⟨M.2.1.toSubmodule,solution_dim _,meets⟩
  obtain ⟨⟨z,hz⟩,eq⟩ := (generic_framed_bijective hk hm cap total y hy).surjective P
  have hz' : AlgebraicIndependent k (values (a:=a) z) := by
    rw [values,hz]
    exact hy
  have reg := (generic_differential hk hm cap total z hz').injective
  have tails := tail_of_injective z reg
  have inj := generic_frame_injective hk (FrameMap.forget z) hz'
  have lines := lines_at z (marks_of_frames z inj) tails
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have graph : (D.source _ x).2.1 = H z.1.1 := by
    apply Grassmannian.ext
    rw [H_eq_graph]
    exact congrArg Subtype.val eq.symm
  have cols (i : ι) : ((D.source _ x).1 i).toSubmodule =
      LinearMap.range (frameLin (FrameMap.forget z) i) := by
    change (M.1 i).toSubmodule = _
    rw [base,hz]
    rfl
  exact ⟨lift_of_injective z dim lines e reg (open_at z tails) inj D x graph cols,
    local_lift_of_injective z dim lines e reg (open_at z tails) inj D x graph cols⟩

theorem generic_liftsAt
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : D.target _ (x ≫ D.proj) = inputPoints y (generic_frame_injective hk y hy)) :
    LiftsAt D.proj x :=
  (generic_lifting_tests hk hm cap total y hy D x hx).1

theorem generic_local_liftsAt
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : D.target _ (x ≫ D.proj) = inputPoints y (generic_frame_injective hk y hy)) :
    LocalLiftsAt D.proj x :=
  (generic_lifting_tests hk hm cap total y hy D x hx).2

end Witness
end Schubert
