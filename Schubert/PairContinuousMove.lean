module

public import Schubert.PairContinuous
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! # Continuous reconstruction of two solutions in their moving frames -/

noncomputable section
namespace Schubert.Pair
open FrameMap

variable {K α β ι T : Type} [Field K] [TopologicalSpace K] [Fintype β]
  [TopologicalSpace T] {a : ι → ℕ}

theorem unflatten_continuous {u : T → SrcIdx α β a → K} (h : Continuous u) :
    Continuous (fun t => (sEquiv (a:=a)).symm (u t)) := by
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_
    (Continuous.prodMk ?_ ?_))
  · exact continuous_matrix fun b j => continuous_pi_iff.mp h (.inr (.inl (b,j)))
  · exact continuous_pi fun i => continuous_pi fun j =>
      continuous_pi_iff.mp h (.inr (.inr (.inl ⟨i,j⟩)))
  · exact continuous_pi fun i => continuous_pi fun j =>
      continuous_pi_iff.mp h (.inl (.inl (j,i)))
  · exact continuous_pi fun i => continuous_matrix fun r j =>
      continuous_pi_iff.mp h (.inr (.inr (.inr ⟨i,r,j⟩)))
  exact continuous_pi fun i => continuous_matrix fun b j =>
    continuous_pi_iff.mp h (.inl (.inr (⟨i,j⟩,b)))

theorem decode_continuous {u : T → Index α β a → K} (h : Continuous u) :
    Continuous (fun t => decode (a:=a) (u t)) := by
  refine Continuous.prodMk (unflatten_continuous (a:=a) ?_)
    (unflatten_continuous (a:=a) ?_)
  · exact continuous_pi fun i => continuous_pi_iff.mp h (.inl i)
  exact continuous_pi fun i => continuous_pi_iff.mp h (.inr i)

variable [IsTopologicalDivisionRing K] [CharZero K] [Fintype α] [DecidableEq α]
  {z w : SFrame K α β a} {J : Finset α} {S : Finset ι} {p : Pivot β a S}
  {c : Chart z w J S p}

theorem Chart.move_continuous (hc : AlgebraicIndependent ℚ c.parameters)
    (x : T → Slots J S p → K) (ct : Continuous x)
    (hx : ∀ t, AlgebraicIndependent ℚ (x t)) :
    Continuous (fun t => Chart.move hc (x t) (hx t)) := by
  exact decode_continuous (a:=a) (continuous_pi fun j =>
    transport_continuous hc x ct hx (c.rational ℚ j))

end Schubert.Pair
