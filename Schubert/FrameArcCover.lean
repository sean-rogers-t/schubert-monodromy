module

public import Schubert.FrameArcCoordinates

@[expose] public section

/-! # One fixed graph chart at the generic branch value

The competing sheets are regular, so moved graphs and marks have the
free coordinates provided by field derivations. That is enough to undo
all row and column permutations, returning every solution to this chart.
-/

noncomputable section
namespace Schubert.FrameArc
open FrameMap FrameInputs Intrinsic Matrix Reindex Augmented Global Module ChartInputs

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Fintype α] [Fintype β] {a : ι → ℕ}

local notation "d" => fun i => Fintype.card β - a i

theorem original_coefficient {y : Target E α β d} {M : Family y}
    {p : Equiv.Perm (α ⊕ β)} {q : Cols d} {w : SFrame E α β a}
    (h : Presents y M p q w) (non : ∀ i j, w.1.2 i j ≠ 0) (i : ι) :
    ∃ l : Fin (d i) → E, frame y i (1,-l) ∈ M.fst.val := by
  let u : Option (Fin (d i)) → E := fun j => ((q i).symm j).elim 1 (-w.1.2 i)
  have hn : u none ≠ 0 := by
    unfold u
    cases (q i).symm none with
    | none => exact one_ne_zero
    | some j => exact neg_ne_zero.mpr (non i j)
  let t := fun j => u (some j)
  have eq : (u (q i none),fun j => u (q i (some j))) = (1,-w.1.2 i) := by
    simp [u]
    rfl
  have combo := rearrange_combo y p q i u
  rw [eq,← h.1,normalized_mark] at combo
  have mem : Reindex.rows E p (frame y i (u none,t)) ∈
      M.fst.val.map (Reindex.rows E p).toLinearMap := by
    rw [h.2.1]
    exact ⟨w.2.1 i,combo⟩
  obtain ⟨v,hv,he⟩ := mem
  have hv' : frame y i (u none,t) ∈ M.fst.val :=
    (Reindex.rows E p).injective he ▸ hv
  refine ⟨-((u none)⁻¹ • t),?_⟩
  have scale : ((1 : E),(u none)⁻¹ • t) = (u none)⁻¹ • (u none,t) :=
    Prod.ext (inv_mul_cancel₀ hn).symm rfl
  rw [neg_neg,scale,map_smul]
  exact M.fst.val.smul_mem _ hv'

variable [Fintype ι] [DecidableEq β] [DecidableEq ι] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem regular_cover (h : Survives k e z)
    (M : Family (mapTarget E (forget z)))
    (reg : Regular M.fst.val (planes (mapTarget E (forget z)))) :
    ∃ w : SFrame E α β a, forget w = mapTarget E (forget z) ∧ graph w = M.fst.val := by
  classical
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let y := mapTarget E (forget z)
  obtain ⟨p,q,w,pres⟩ := presents y M
  have reg' : Regular (graph w) (planes (forget w)) := by
    rw [pres.1,graph,← pres.2.1,regular_rearrange]
    exact reg
  have inj : ∀ i, Function.Injective (frame (forget w) i) := by
    rw [pres.1]
    exact inj_permute y p q (extended_frames h)
  have sur : Function.Surjective (differential w) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (regular_iff_allowed _ _ inj).mp reg']
    exact allowed_le w
  have dim := (sourceChange e w).finrank_eq.trans (targetChange w).finrank_eq.symm
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur
  have piv := leading_original M.fst.val M.fst.property.1 p w.1.1 pres.2.1
    (general_graph h pres.1 hi)
  obtain ⟨A,hA⟩ := graph_of_pivot M.fst.val _ piv
  rw [rows_refl,Submodule.map_id] at hA
  choose l hl using original_coefficient pres (general_coeff h pres.1 hi)
  have inc : Incident A l y := by
    intro i
    have hm := hl i
    rw [hA] at hm
    obtain ⟨t,ht⟩ := hm
    change (frame y i (1,-l i)).2 = A *ᵥ (frame y i (1,-l i)).1
    rw [← ht]
    rfl
  let P : Incidence E α β d := ⟨((A,l),y),inc⟩
  exact ⟨incidenceEquiv.symm P,forget_incidenceEquiv_symm P,hA.symm⟩

theorem branch_surjective (h : Survives k e z) :
    Function.Surjective (framedSolution (mapTarget E (forget z)) (extended_frames h)) := by
  classical
  intro H
  by_cases reg : Regular H.val (planes (mapTarget E (forget z)))
  · obtain ⟨m⟩ := marks_nonempty H
    obtain ⟨w,hw,he⟩ := regular_cover h ⟨H,m⟩ reg
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  · exact ⟨⟨mapSource E z,map_forget E z⟩,
      Subtype.ext (unique_plane h H.val H.property.1 reg).symm⟩

end Schubert.FrameArc
