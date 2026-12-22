module

public import Schubert.GrassField
public import Schubert.RecoverPlane

@[expose] public section

/-! # One critical solution among all Grassmannian points

Use quotient rank as in Mathlib. The distinguished lift is presented
by moving frames. The quantifier over competing subspaces has no graph,
pivot, selected mark or auxiliary basis restriction.
-/

noncomputable section
namespace Schubert.Intrinsic
open Module Matrix FrameMap FrameInputs ChartInputs Augmented

variable {K E α β ι : Type*} [Field K] [Field E] [Fintype α] {d : ι → ℕ}

theorem frame_inj (z : Source K α β d) (marks : ∀ i, z.2.1 i ≠ 0)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) (i : ι) :
    Function.Injective (frame (forget z) i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,x⟩ hx
  have zero := congrArg (project z.1.1.mulVecLin) hx
  rw [project_frame,map_zero] at zero
  have eq : (t,x) = t • ((1 : K), -z.1.2 i) := by
    refine Prod.ext (mul_one t).symm ?_
    change x = t • (-z.1.2 i)
    rw [smul_neg, eq_neg_iff_add_eq_zero]
    exact inj i (zero.trans (mulVec_zero _).symm)
  rw [eq,map_smul,normalized_mark] at hx
  have nt : inc z.1.1.mulVecLin (z.2.1 i) ≠ 0 := fun he => marks i (congrArg Prod.fst he)
  have ht := (smul_eq_zero.mp hx).resolve_right nt
  rw [eq,ht,zero_smul]

/-- The unframed compatibility projection is surjective precisely when
the original moving-frame differential is surjective. -/
theorem intrinsic_iff (z : Source K α β d) (marks : ∀ i, z.2.1 i ≠ 0)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    Function.Surjective (GrassField.projection (graph z) (planes (forget z))) ↔
      Function.Surjective (differential z) := by
  rw [GrassField.surjective_iff, regular_iff_allowed _ _ (frame_inj z marks inj),
    allowed_eq_range z inj, LinearMap.range_eq_top]

variable {k : Type*} [Field k] [Algebra k K] [Fintype β] [Fintype ι]
  [DecidableEq ι] [DecidableEq β] {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a}
  {z : SFrame K α β a}

theorem tail_inj (h : Survives k e z) (i : ι) : Function.Injective (z.2.2.2 i).mulVec := by
  have hi := T_injective_of_surj h.rows i
  rw [FrameInputs.T_eq _ _ (coeffs z) i] at hi
  exact hi

variable [Algebra K E]

theorem extended_inj (h : Survives k e z) (i : ι) :
    Function.Injective ((mapSource E z).2.2.2 i).mulVec :=
  FrameMap.map_injective (algebraMap K E) _ (tail_inj h i)

theorem extended_marks (h : Survives k e z) (i : ι) : (mapSource E z).2.1 i ≠ 0 := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (h.marks i)
  exact Function.ne_iff.mpr ⟨r,(map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hr⟩

theorem extended_frames (h : Survives k e z) (i : ι) :
    Function.Injective (frame (mapTarget E (forget z)) i) := by
  rw [← map_forget]
  exact frame_inj _ (extended_marks h) (extended_inj h) i

abbrev SolutionsGr (K α β : Type*) [Field K] [Fintype β] :=
  Module.Grassmannian K (Ambient K α β) (Fintype.card β)

abbrev InputsGr (K α β : Type*) [Field K] [Fintype α] [Fintype β] {ι : Type*} (d : ι → ℕ) :=
  ∀ i, Module.Grassmannian K (Ambient K α β) (Fintype.card α + Fintype.card β - (1 + d i))

/-- Criticality on actual subspaces. For line intersections these
are precisely the marked compatibility equations. -/
def Critical (H : SolutionsGr K α β) (P : InputsGr K α β d) : Prop :=
  (∀ i, Meets H.toSubmodule (P i).toSubmodule) ∧
  ¬ Function.Surjective (GrassField.projection H.toSubmodule (fun i => (P i).toSubmodule))

/-- Any independently framed inputs give points of the target Grassmannians. -/
def inputPoints (y : Target K α β d) (inj : ∀ i, Function.Injective (frame y i)) :
    InputsGr K α β d := fun i => GrassField.ofSubmodule (planes y i) _ (by
  have bound := (planes y i).finrank_le
  rw [planes,LinearMap.finrank_range_of_inj (inj i), finrank_prod,finrank_self,finrank_pi,
    Fintype.card_fin, finrank_prod,finrank_pi,finrank_pi] at bound ⊢
  omega)

variable [CharZero K] [DecidableEq α]

/-- For any extension of the generic divisor field, the target planes
have exactly one intrinsically critical solution, including candidates
outside the original framed chart. -/
theorem one_critical (h : Survives k e z) (E : Type*) [Field E] [Algebra K E] :
    ∃! H : SolutionsGr E α β,
      Critical H (inputPoints (mapTarget E (forget z)) (extended_frames h)) := by
  let w := mapSource E z
  have dim : finrank E (graph w) = Fintype.card α := by
    rw [graph,LinearMap.finrank_range_of_inj (inc_injective _),finrank_pi]
  let H := GrassField.ofSubmodule (graph w) (Fintype.card β) (by
    rw [dim,finrank_prod,finrank_pi,finrank_pi])
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i
    change Meets (graph w) (planes (mapTarget E (forget z)) i)
    rw [← map_forget]
    refine ⟨_,⟨(1,-w.1.2 i),rfl⟩,?_,?_⟩
    · rw [normalized_mark]
      exact ⟨_,rfl⟩
    · rw [normalized_mark]
      exact fun hz => extended_marks (E := E) h i (congrArg Prod.fst hz)
  · change ¬ Function.Surjective (GrassField.projection (graph w)
      (planes (mapTarget E (forget z))))
    rw [← map_forget, intrinsic_iff _ (extended_marks h) (extended_inj h)]
    obtain ⟨_,_,_,_,y,ne,_,hl⟩ := h.local_data
    exact ramified_map e z y ne hl
  · intro P hp
    have hd := GrassField.dimension P
    rw [finrank_prod,finrank_pi,finrank_pi] at hd
    apply Module.Grassmannian.ext
    apply unique_plane h P.toSubmodule (Nat.add_right_cancel hd)
    exact fun ok => hp.2 ((GrassField.surjective_iff _ _).mpr ok)

end Schubert.Intrinsic
