module

public import Schubert.ClosedInputs

@[expose] public section

/-!
# Actual inputs are Zariski dense in every locally closed family

In particular the common open of good branch values is tested by
actual tuples over the ground field. We take Zariski closures in the
original parameter scheme, including its non-closed points.
-/

noncomputable section
namespace Schubert.Divisorial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Relative IsLocalRing

universe u
variable (K α β : Type u) [Field K] [Fintype α] [Fintype β] {ι : Type u}
    [Fintype ι] (a : ι → ℕ)

theorem branch_locally_closed : IsLocallyClosed (branchSet K α β a) := by
  let U : Set (Base K α β a) := {y | ∃ V : (Base K α β a).Opens,
    y ∈ V ∧ Etale (projection K α β a ∣_ V)}
  have ho : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨V,h,e⟩
    exact ⟨V,fun z hz => ⟨V,hz,e⟩,V.isOpen,h⟩
  have eq : branchSet K α β a = (finiteOpen K α β a : Set _) ∩ Uᶜ :=
    Set.ext (branch_iff K)
  rw [eq]
  exact (finiteOpen K α β a).isOpen.isLocallyClosed.inter ho.isClosed_compl.isLocallyClosed

variable [IsAlgClosed K]

theorem closed_input_image (S : Set (Base K α β a)) :
    (fun B => (closedInputs K α β a B).val) ''
      {B | (closedInputs K α β a B).val ∈ S} = S ∩ closedPoints (Base K α β a) := by
  ext x
  constructor
  · rintro ⟨B,h,rfl⟩
    exact ⟨h,(closedInputs K α β a B).property⟩
  · rintro ⟨hx,hc⟩
    obtain ⟨B,hB⟩ := (closedInputs K α β a).surjective ⟨x,hc⟩
    exact ⟨B,by change (closedInputs K α β a B).val ∈ S; rw [hB]; exact hx,
      congrArg Subtype.val hB⟩

theorem closure_closed_inputs (S : Set (Base K α β a)) (h : IsLocallyClosed S) :
    closure ((fun B => (closedInputs K α β a B).val) ''
      {B | (closedInputs K α β a B).val ∈ S}) = closure S := by
  have := base_structure_lfp K α β a
  have := LocallyOfFiniteType.jacobsonSpace (prod.fst : Base K α β a ⟶ Spec ↧K)
  rw [closed_input_image,JacobsonSpace.closure_inter_closedPoints_eq_closure h]

theorem closure_closed_branch (V : (Base K α β a).Opens)
    (dense : closure (branchSet K α β a ∩ (V : Set _)) = closure (branchSet K α β a)) :
    closure ((fun B => (closedInputs K α β a B).val) ''
      {B | (closedInputs K α β a B).val ∈ branchSet K α β a ∩ (V : Set _)}) =
      closure (branchSet K α β a) :=
  (closure_closed_inputs K α β a _ ((branch_locally_closed K α β a).inter
    V.isOpen.isLocallyClosed)).trans dense

theorem exists_closed_branch {V : (Base K α β a).Opens}
    (h : (branchSet K α β a ∩ (V : Set _)).Nonempty) :
    ∃ B, (closedInputs K α β a B).val ∈ branchSet K α β a ∩ (V : Set _) := by
  have := base_structure_lfp K α β a
  have := LocallyOfFiniteType.jacobsonSpace (prod.fst : Base K α β a ⟶ Spec ↧K)
  have hx := nonempty_inter_closedPoints h ((branch_locally_closed K α β a).inter
    V.isOpen.isLocallyClosed)
  rw [← closed_input_image] at hx
  obtain ⟨_,B,hB,_⟩ := hx
  exact ⟨B,hB⟩

end Schubert.Divisorial
