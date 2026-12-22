module

public import Schubert.SurvivingExtras

@[expose] public section

/-!
# Critical graph charts after an arbitrary permutation of ambient rows

Only the incidence subspace changes its graph coordinates. The normalized
column coefficients are held fixed. Transversality is transported with
the intrinsic compatibility equations rather than by formally differentiating
a change of rational charts.
-/

noncomputable section
namespace Schubert.FrameMap
open Module Matrix MvPolynomial Augmented Framed Reindex FrameInputs ChartInputs Intrinsic

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype α] [Fintype β]
  [Fintype ι] [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}
  {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- Every row pivot of a surviving graph is invertible. -/
theorem Survives.leading_bijective (h : Survives k e z) (p : Equiv.Perm (α ⊕ β)) :
    Function.Bijective (leading (graph z) p) := by
  classical
  let u : α ↪ α ⊕ β := ⟨p ∘ Sum.inl, p.injective.comp Sum.inl_injective⟩
  have hi : Function.Injective (leading (graph z) p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v,hv⟩ := x.property
    have zero : v = 0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero (independent_pivot u z.1.1 h.independent_graph)
      rw [mulVec_zero]
      funext i
      rw [pivot_mul, hv]
      change coord x.val (p (.inl i)) = 0
      rw [← coord_rows]
      exact congrFun hx i
    apply Subtype.ext
    rw [← hv,zero,map_zero]
    rfl
  have dim : finrank K (graph z) = finrank K (α → K) := by
    rw [graph,LinearMap.finrank_range_of_inj (inc_injective _)]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩

theorem Survives.graph_at (h : Survives k e z) (p : Equiv.Perm (α ⊕ β)) :
    ∃ A : Matrix β α K, (graph z).map (Reindex.rows K p).toLinearMap =
      LinearMap.range (inc A.mulVecLin) :=
  graph_of_pivot _ _ (h.leading_bijective p)

omit [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] [DecidableEq β] in
theorem frame_rows {d : ι → ℕ} (y : Target K α β d)
    (p : Equiv.Perm (α ⊕ β)) (i : ι) (x : K × (Fin (d i) → K)) :
    frame (rearrange y p (fun _ => Equiv.refl _)) i x = Reindex.rows K p (frame y i x) :=
  rearrange_combo y p (fun _ => Equiv.refl _) i (fun j => j.elim x.1 x.2)

/-- A surviving critical frame has a presentation with the same normalized
marks and singular differential after any row permutation. -/
theorem Survives.rearrange_critical (h : Survives k e z) (p : Equiv.Perm (α ⊕ β)) :
    ∃ w : SFrame K α β a, forget w = rearrange (forget z) p (fun _ => Equiv.refl _) ∧
      graph w = (graph z).map (Reindex.rows K p).toLinearMap ∧
      w.1.2 = z.1.2 ∧ ¬ Function.Surjective (differential w) := by
  let y := rearrange (forget z) p (fun _ => Equiv.refl _)
  obtain ⟨A,hA⟩ := h.graph_at p
  have incident : Incident A z.1.2 y := by
    intro i
    have mem : frame y i (1,-z.1.2 i) ∈ LinearMap.range (inc A.mulVecLin) := by
      rw [← hA,frame_rows,normalized_mark]
      exact ⟨_,⟨_,rfl⟩,rfl⟩
    obtain ⟨t,ht⟩ := mem
    change (frame y i (1,-z.1.2 i)).2 = A *ᵥ (frame y i (1,-z.1.2 i)).1
    rw [← ht]
    rfl
  let M : Incidence K α β (fun i => Fintype.card β - a i) := ⟨((A,z.1.2),y),incident⟩
  let w := incidenceEquiv.symm M
  have hw : forget w = y := forget_incidenceEquiv_symm M
  have hg : graph w = (graph z).map (Reindex.rows K p).toLinearMap := hA.symm
  refine ⟨w,hw,hg,rfl,?_⟩
  intro sur
  have marks : ∀ i, w.2.1 i ≠ 0 := by
    apply Global.marks_of_frames w
    rw [hw]
    intro i s t he
    rw [frame_rows,frame_rows] at he
    exact frame_inj z h.marks (tail_inj h) i ((Reindex.rows K p).injective he)
  have dim := (sourceChange e w).finrank_eq.trans (targetChange w).finrank_eq.symm
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur
  have reg := (intrinsic_iff w marks (tail_of_injective w inj)).mpr sur
  rw [GrassField.surjective_iff,hg,hw,regular_rearrange,
    ← GrassField.surjective_iff,intrinsic_iff z h.marks (tail_inj h)] at reg
  have dim' := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  exact (jacobian_ne_iff (k:=k) e z).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim').mpr reg) h.critical

end Schubert.FrameMap
