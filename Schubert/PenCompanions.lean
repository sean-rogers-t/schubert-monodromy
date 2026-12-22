module

public import Schubert.PenSolutions

@[expose] public section

/-! # All ordinary local branches as unmarked Grassmannian points -/

noncomputable section
namespace Schubert.PenSolutions
open FrameMap Intrinsic FrameInputs Global Reindex Analytic Module Topology Filter

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (Y : ℂ → TargetSpace α β a) (b : ℂ)

include cap total

theorem ordinary (cont : Continuous Y)
    (inj : ∀ i, Function.Injective (frame (Y b) i)) (lines : Lines (Y b))
    (H : Solutions (Fintype.card α) (planes (Y b))) (reg : Regular H.val (planes (Y b))) :
    ∃ P : ℂ → SolutionsGr ℂ α β, P b = point H ∧
      ∀ᶠ t in 𝓝 b, ContinuousAt P t ∧ IsSolution (Y t) (P t) := by
  obtain ⟨F,hf,start,sol⟩ := solution_section cap total (inverse α β a) b Y
    (Eventually.of_forall (fun _ => cont.continuousAt)) inj H.val H.property.1 (lines H) reg
  have size : Fintype.card α + Fintype.card β = finrank ℂ (Ambient ℂ α β) := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  refine ⟨fun t => planeRange size (F t) (hf t),Grassmannian.ext start,?_⟩
  exact sol.mono fun t ht => ⟨continuousAt_plane_range size F hf t ht.1,ht.2⟩

theorem others (cont : Continuous Y)
    (inj : ∀ i, Function.Injective (frame (Y b) i)) (lines : Lines (Y b))
    (H : Solutions (Fintype.card α) (planes (Y b)))
    (reg : ∀ G : Solutions (Fintype.card α) (planes (Y b)), G ≠ H → Regular G.val (planes (Y b)))
    (fin : Finite (Solutions (Fintype.card α) (planes (Y b))))
    {d : ℕ} (size : Nat.card (Solutions (Fintype.card α) (planes (Y b))) + 1 = d) :
    ∃ W : Fin (d - 2) → ℂ → SolutionsGr ℂ α β,
      (∀ i, ∀ᶠ t in 𝓝 b, ContinuousAt (W i) t ∧ IsSolution (Y t) (W i t)) ∧
      Function.Injective (fun i => W i b) ∧ (∀ i, point H ≠ W i b) := by
  classical
  let := Fintype.ofFinite (Solutions (Fintype.card α) (planes (Y b)))
  have card : Fintype.card {G // G ≠ H} = d - 2 := by
    rw [Fintype.card_subtype_compl (fun G => G = H),Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    omega
  let E := (Fintype.equivFinOfCardEq card).symm
  choose W eq good using fun j => ordinary cap total Y b cont inj lines (E j).val
    (reg _ (E j).property)
  refine ⟨W,good,?_,?_⟩
  · intro i j e
    exact E.injective (Subtype.ext (point_injective _ ((eq i).symm.trans (e.trans (eq j)))))
  · intro i e
    exact (E i).property (point_injective _ ((eq i).symm.trans e.symm))

end Schubert.PenSolutions
