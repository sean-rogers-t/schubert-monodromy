module

public import Schubert.AnalyticCompanions
public import Schubert.AnalyticArc
public import Schubert.AnalyticCover
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

open scoped Classical
open Augmented

abbrev TargetSpace (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) :=
  Target ℂ α β (fun i => Fintype.card β - a i)

def RegularInverse (α β : Type) [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ) : Prop :=
  ∀ z : SFrame ℂ α β a, Function.Bijective (differential z) →
    ∃ e : OpenPartialHomeomorph (SFrame ℂ α β a) (TargetSpace α β a),
      z ∈ e.source ∧ forget = ⇑e

def independentSet (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) :
    Set (TargetSpace α β a) :=
  {y | AlgebraicIndependent ℚ (tEquiv (a:=a) y)}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)



include hk hm cap total in
theorem cover_of_inverse (inv : RegularInverse α β a) :
    IsCoveringMap (projection ℂ α β a) := by
  apply cover_of_constant _ _ _ (count hk hm cap total)
  apply local_restrict (independentSet α β a) (f:=forget)
  intro z hz
  exact inv z (generic_differential hk hm cap total z
    (show AlgebraicIndependent ℚ (values z) from hz))

theorem complex_uncountable : Uncountable ℂ :=
  Complex.ofReal_injective.uncountable

theorem embeds_ring (K : Type) [Field K] [CharZero K] [Countable K] : Nonempty (K →+* ℂ) := by
  have := complex_uncountable
  exact (embeds K ℂ).map AlgHom.toRingHom

include hm cap total in
theorem swap_of_inverse (pos : ∀ i, 0 < a i) (hd : 1 < Divisorial.sheetCount ℚ α β a hk)
    (inv : RegularInverse α β a) :
    let h := cover_of_inverse hk hm cap total inv
    ∃ b : Base ℂ α β a, ∃ γ : FundamentalGroup (Base ℂ α β a) b,
      (h.monodromyPerm b γ).IsSwap := by
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨K,_,A,_,_,z,h,cnt⟩ := Divisorial.fold_with_count ℚ hk hm pos cap total e hd
  obtain ⟨φ⟩ := embeds_ring K
  let : Algebra K ℂ := φ.toAlgebra
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let d := Divisorial.sheetCount ℚ α β a hk
  obtain ⟨v,dir⟩ := FrameArc.direction h
  obtain ⟨U,inj,over,reg⟩ := companions h d hd (cnt ℂ)
  let Z : ℂ → SFrame ℂ α β a := FrameArc.lift z v
  have cont : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have fc : Continuous (forget ∘ Z) := by
    rw [show forget ∘ Z = fun t : ℂ => mapTarget ℂ (forget z) +
      t^2 • quadratic (mapSource ℂ z) (mapSource ℂ v) from funext (fun t => dir.expansion t)]
    exact continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have bad : {t | forget (Z t) ∉ independentSet α β a}.Countable := by
    apply (countable_algebraic (K:=K) (E:=ℂ)).mono
    exact fun t ht => Classical.byContradiction fun hu => ht (dir.target h hk hm hu)
  have atzero : forget (Z 0) = mapTarget ℂ (forget z) := by
    change forget (FrameArc.lift z v (0:ℂ)) = _
    rw [dir.expansion]
    simp
  refine swap_of_arc (forget : SFrame ℂ α β a → _) (independentSet α β a)
    (cover_of_inverse hk hm cap total inv) d (count hk hm cap total) Z cont fc dir.paired
    (fun t ht eq => dir.distinct ht (congrArg (fun w => w.1.1) eq)) bad U inj
    (fun i => (over i).trans atzero.symm) ?_
  rintro _ ⟨i,rfl⟩
  exact inv _ (reg i)

end Schubert.Analytic
