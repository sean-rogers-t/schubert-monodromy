module

public import Schubert.PairPivot
public import Schubert.BoundaryGraphs
public import Schubert.PairBasis

@[expose] public section

/-!
# Coordinates of a pair of graph solutions

The first graph, upper tails and marking coefficients are unrestricted.
Use J as pivot columns for the graph difference and S for coincident
marks. At each other mark retain the second vector, the difference of
coefficient vectors and all but one column of the first projected tail.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap Matrix

universe u
variable {k K α β ι : Type u} [Field k] [Field K] [Algebra k K]
  [Fintype β] {a : ι → ℕ}

abbrev Rest {γ : Type u} (I : Finset γ) := {j : γ // j ∉ I}

abbrev Pivot (β : Type u) [Fintype β] (a : ι → ℕ) (S : Finset ι) :=
  ∀ i : Rest S, Fin (Fintype.card β - a i.val)

abbrev Slots (J : Finset α) (S : Finset ι) (p : Pivot β a S) :=
  Extra α β a ⊕ (β × J) ⊕ (J × Rest J) ⊕
    (S × Rest J) ⊕ (Σ i : S, β × Fin (Fintype.card β - a i.val)) ⊕
    (Rest S × α) ⊕ (Σ i : Rest S, Fin (Fintype.card β - a i.val)) ⊕
    (Σ i : Rest S, β × {j // j ≠ p i})

variable [Fintype α] [DecidableEq α]

structure Chart (z w : SFrame K α β a) (J : Finset α) (S : Finset ι) (p : Pivot β a S) where
  U : Matrix J α K
  factor : Factor (w.1.1 - z.1.1) J U
  same : forget z = forget w
  shared : ∀ i ∈ S, z.1.2 i - w.1.2 i = 0
  pivot : ∀ i : Rest S, (z.1.2 i.val - w.1.2 i.val) (p i) ≠ 0

variable {z w : SFrame K α β a} {J : Finset α} {S : Finset ι} {p : Pivot β a S}

namespace Chart

def parameters (c : Chart z w J S p) : Slots J S p → K
  | .inl t => extras z t
  | .inr (.inl (b,j)) => (w.1.1 - z.1.1) b j.val
  | .inr (.inr (.inl (j,t))) => c.U j t.val
  | .inr (.inr (.inr (.inl (i,t)))) => w.2.1 i.val t.val
  | .inr (.inr (.inr (.inr (.inl ⟨i,b,t⟩)))) => z.2.2.2 i.val b t
  | .inr (.inr (.inr (.inr (.inr (.inl (i,t)))))) => w.2.1 i.val t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))))) =>
    (z.1.2 i.val - w.1.2 i.val) j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,b,t⟩)))))) => z.2.2.2 i.val b t.val

theorem shared_iff (c : Chart z w J S p) (i : ι) :
    i ∈ S ↔ z.1.2 i - w.1.2 i = 0 := by
  refine ⟨c.shared i,fun h => ?_⟩
  by_contra hi
  exact c.pivot ⟨i,hi⟩ (congrFun h _)

theorem mark_equation (c : Chart z w J S p) (i : ι) :
    z.2.1 i = w.2.1 i - z.2.2.1 i *ᵥ (z.1.2 i - w.1.2 i) := by
  have eq := congrArg (fun y => y.2.1 i) c.same
  have eqG := congrArg (fun y => y.2.2.1 i) c.same
  change z.2.2.1 i = w.2.2.1 i at eqG
  change w0 z i = w0 w i at eq
  rw [w0,w0,← eqG] at eq
  rw [mulVec_sub,eq_sub_iff_add_eq,← add_sub_assoc,eq,add_sub_cancel_right]

theorem kernel (c : Chart z w J S p) (i : S) :
    c.U *ᵥ w.2.1 i.val = 0 := by
  apply c.factor.inj
  rw [mulVec_zero,mulVec_mulVec,← c.factor.eq,Boundary.graph_difference c.same,
    c.shared i.val i.property,mulVec_zero]

theorem shared_mem (c : Chart z w J S p) (i : S) :
    w.2.1 i.val ∈ LinearMap.ker (w.1.1 - z.1.1).mulVecLin := by
  rw [LinearMap.mem_ker,mulVecLin_apply,Boundary.graph_difference c.same,
    c.shared i.val i.property,mulVec_zero]

end Chart
end Schubert.Pair
