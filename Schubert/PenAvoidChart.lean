module

public import Schubert.PenAvoidBranch
public import Schubert.AnalyticPivot

@[expose] public section

/-! # Nonregular solutions in a permuted graph chart

A row permutation and individual column permutations give a chart at
any specified solution. The same permutation of raw coordinates applies
to the pencil and to its velocity.
-/

noncomputable section
namespace Schubert.PenAvoid
open FrameMap FrameInputs Intrinsic Global Reindex Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- Any nonregular solution, without an initial graph assumption, has
a chart in which the differential is not surjective. -/
theorem critical_pivot (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target ℂ α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (H : Solutions (Fintype.card α) (planes y))
    (sing : ¬ Regular H.val (planes y)) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) (z : SFrame ℂ α β a),
      forget z = rearrange y p q ∧ H.val.map (Reindex.rows ℂ p).toLinearMap = graph z ∧
      (∀ i, z.2.1 i ≠ 0) ∧ ¬ Function.Surjective (differential z) := by
  classical
  obtain ⟨M⟩ := marks_nonempty H
  obtain ⟨p,q,z,h⟩ := presents y ⟨H,M⟩
  have hg : H.val.map (Reindex.rows ℂ p).toLinearMap = graph z := h.2.1
  have hi : ∀ i, Function.Injective (frame (forget z) i) := by
    rw [h.1]
    exact rearrange_inj p y inj q
  have marks := marks_of_frames z hi
  refine ⟨p,q,z,h.1,hg,marks,fun sur => sing ?_⟩
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  have iz := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur
  rw [← regular_rearrange y p q H.val,hg,← h.1,← GrassField.surjective_iff,
    intrinsic_iff z marks (tail_of_injective z iz)]
  exact sur

/-- A single condition on all reindexings of the target coordinates. -/
def NoTangency (e : TgtIdx α β a → Prop) [DecidablePred e]
    (x v : TgtIdx α β a → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (TgtIdx α β a)) (t : ℂ) (z w : SFrame ℂ α β a),
    values z = affine e x v t ∘ σ →
    tEquiv (a := a) (differential z w) = (fun j => if e (σ j) then v (σ j) else 0) →
    Function.Bijective (differential z)

omit [Fintype ι] in
theorem outside_range (e : TgtIdx α β a → Prop) [DecidablePred e]
    {x v : TgtIdx α β a → ℂ} (h : NoTangency e x v)
    (t : ℂ) (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (z : SFrame ℂ α β a)
    (hz : forget z = rearrange ((tEquiv (a := a)).symm (affine e x v t)) p q)
    (hs : ¬ Function.Surjective (differential z)) :
    rearrange ((tEquiv (a := a)).symm (fun j => if e j then v j else 0)) p q ∉
      LinearMap.range (differential z) := by
  rintro ⟨w,hw⟩
  have hv : values z = affine e x v t ∘ permute (a := a) p q := by
    rw [values,hz,permute_target,LinearEquiv.apply_symm_apply]
  apply hs
  refine (h _ t z w hv ?_).2
  rw [hw,permute_target,LinearEquiv.apply_symm_apply]
  rfl

/-- All other solutions have regular charts. The choices of row and
column permutations can depend on the solution. -/
theorem companion_chart (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target ℂ α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (h : Divisorial.SimpleInput ℂ (a := a) (inputPoints y inj))
    (H G : Solutions (Fintype.card α) (planes y))
    (sing : ¬ Regular H.val (planes y)) (ne : G ≠ H) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) (z : SFrame ℂ α β a),
      forget z = rearrange y p q ∧ G.val.map (Reindex.rows ℂ p).toLinearMap = graph z ∧
      (∀ i, z.2.1 i ≠ 0) ∧ Function.Bijective (differential z) := by
  have reg : Regular G.val (planes y) := by
    by_contra bad
    exact ne ((Divisorial.SimpleInput.unique ℂ h).unique bad sing)
  exact solution_pivot cap total y inj G.val G.property.1 (h.2.1 G) reg

end Schubert.PenAvoid
