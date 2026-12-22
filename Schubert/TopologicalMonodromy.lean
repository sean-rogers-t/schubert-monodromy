module

public import Schubert.AnalyticUnframed
public import Schubert.AnalyticIncidence
public import Schubert.IndependentMonodromy
public import Schubert.TransverseOpen

@[expose] public section

/-!
# The topological theorem on the actual space of transverse instances
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

open Global Divisorial

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)


include hm cap total in
theorem number (B : Locus α β a) :
    Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
    Nat.card (Solutions (Fintype.card α) (underlying B.val)) =
      sheetCount ℂ α β a hk :=
  transverse_count ℂ hk hm cap total B.val B.property

include hm cap total in
theorem same_degree :
    sheetCount ℚ α β a hk = sheetCount ℂ α β a hk := by
  obtain ⟨B⟩ := (locus_connected hk hm cap total).nonempty
  have cn := transverse_count ℚ hk hm cap total B.val B.property
  exact cn.2.symm.trans (number hk hm cap total B).2

include hk hm cap total in
theorem transverseCover : IsCoveringMap (project α β a) :=
  transverse_cover hk cap total _ (number hk hm cap total)

include hk hm cap total in
theorem monodromy (pos : ∀ i, 0 < a i) (B : Locus α β a) :
    Function.Surjective (action (transverseCover hk hm cap total) B) := by
  have := complex_uncountable
  obtain ⟨y⟩ := nonempty_base ℂ α β a
  exact unframed_action hk hm cap total (covering hk hm cap total) _ y
    (full hk hm cap total pos y) B

include hk hm cap total in
theorem topological_theorem (pos : ∀ i, 0 < a i) :
    PathConnectedSpace (Locus α β a) ∧
    ∃ cov : IsCoveringMap (project α β a),
    ∀ B : Locus α β a, Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B.val)) = sheetCount ℂ α β a hk ∧
      Function.Surjective (action cov B) :=
  ⟨locus_connected hk hm cap total,transverseCover hk hm cap total,fun B =>
    ⟨(number hk hm cap total B).1,(number hk hm cap total B).2,monodromy hk hm cap total pos B⟩⟩

end Schubert.Analytic
