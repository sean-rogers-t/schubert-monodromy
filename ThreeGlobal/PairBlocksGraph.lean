module

public import ThreePlane.ChartFunctor
public import Mathlib.Data.Matrix.Block

/-!
# Two graphs preserved by a common matrix

At each vertex work on a common Grassmannian graph chart. The first
graph and the difference of the two graph matrices are variables.
Eliminating the first incidence condition turns the second into an
intertwining relation. All arguments work over commutative rings.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open ThreePlane.Affine Matrix

section Graphs

variable {R S J Q I T : Type} [CommRing R] [CommRing S]
    [Fintype J] [DecidableEq J] [Fintype Q] [Fintype I] [DecidableEq I]

/-- Ordinary containment of the images of the graph submodules. -/
def GraphCarries (M : Matrix (I ⊕ T) (J ⊕ Q) R) (X : Matrix Q J R) (Y : Matrix T I R) : Prop :=
  ∀ v ∈ (graphPlane X).val, M.mulVecLin v ∈ (graphPlane Y).val

theorem graph_mem_iff (Y : Matrix T I R) (u : I → R) (v : T → R) :
    Sum.elim u v ∈ (graphPlane Y).val ↔ v = Y *ᵥ u := by
  change (∃ x, (graphColumns Y).mulVecLin x = Sum.elim u v) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    rw [mulVecLin_apply, graphColumns_apply] at hx
    have h : x = u := funext fun i => congrFun hx (Sum.inl i)
    subst x
    exact funext fun i => (congrFun hx (Sum.inr i)).symm
  · rintro rfl
    exact ⟨u, graphColumns_apply _ _⟩

theorem graphCarries_blocks (A : Matrix I J R) (B : Matrix I Q R)
    (C : Matrix T J R) (D : Matrix T Q R) (X : Matrix Q J R) (Y : Matrix T I R) :
    GraphCarries (fromBlocks A B C D) X Y ↔ C + D * X = Y * (A + B * X) := by
  have hv (u : J → R) :
      (fromBlocks A B C D).mulVecLin ((graphColumns X).mulVecLin u) =
        Sum.elim ((A + B * X) *ᵥ u) ((C + D * X) *ᵥ u) := by
    rw [mulVecLin_apply, mulVecLin_apply, graphColumns_apply, fromBlocks_mulVec,
      add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  constructor
  · intro h
    apply mulVec_injective
    funext u
    have hh := h ((graphColumns X).mulVecLin u) ⟨u, rfl⟩
    rwa [hv, graph_mem_iff, mulVec_mulVec] at hh
  · rintro h _ ⟨u, rfl⟩
    rw [hv, graph_mem_iff, mulVec_mulVec, h]

theorem graphCarries_iff (M : Matrix (I ⊕ T) (J ⊕ Q) R) (X : Matrix Q J R) (Y : Matrix T I R) :
    GraphCarries M X Y ↔ M.toBlocks₂₁ + M.toBlocks₂₂ * X =
      Y * (M.toBlocks₁₁ + M.toBlocks₁₂ * X) := by
  exact (congrArg (fun N => GraphCarries N X Y) (fromBlocks_toBlocks M).symm).to_iff.trans
    (graphCarries_blocks _ _ _ _ X Y)

theorem GraphCarries.map (f : R →+* S) {M : Matrix (I ⊕ T) (J ⊕ Q) R}
    {X : Matrix Q J R} {Y : Matrix T I R} (h : GraphCarries M X Y) :
    GraphCarries (M.map f) (X.map f) (Y.map f) := by
  rw [graphCarries_iff] at h ⊢
  have hh := congrArg (fun N => N.map f) h
  simp only [Matrix.map_add _ (map_add f), Matrix.map_mul] at hh
  exact hh

end Graphs

/-- Dimensions are represented by arbitrary finite index types.
The pivot index is shared by the source and target of the graph map. -/
structure Vertex where
  P : Type
  H : Type
  Q : Type
  [fp : Fintype P]
  [fh : Fintype H]
  [fq : Fintype Q]
  [dp : DecidableEq P]
  [dh : DecidableEq H]
  [dq : DecidableEq Q]

attribute [instance] Vertex.fp Vertex.fh Vertex.fq Vertex.dp Vertex.dh Vertex.dq

abbrev Vertex.Dom (i : Vertex) := i.P ⊕ i.H
abbrev Vertex.Cod (i : Vertex) := i.P ⊕ i.Q
abbrev Vertex.Amb (i : Vertex) := i.Dom ⊕ i.Cod

/-- The two graph matrices are X and X + Y. The chosen pivot minor
of the difference is invertible. Its size may be zero. -/
@[ext] structure Patch (i : Vertex) (R : Type) [CommRing R] where
  X : Matrix i.Cod i.Dom R
  Y : Matrix i.Cod i.Dom R
  pivot : IsUnit Y.toBlocks₁₁

/-- Free upper-right block and the two blocks in the intertwining equation. -/
@[ext] structure Blocks (i j : Vertex) (R : Type) [CommRing R] where
  B : Matrix j.Dom i.Cod R
  U : Matrix j.Dom i.Dom R
  W : Matrix j.Cod i.Cod R

variable {i j : Vertex} {R S : Type} [CommRing R] [CommRing S]

def Patch.map (f : R →+* S) (x : Patch i R) : Patch i S :=
  ⟨x.X.map f, x.Y.map f, x.pivot.map f.mapMatrix⟩

def Blocks.map (f : R →+* S) (u : Blocks i j R) : Blocks i j S :=
  ⟨u.B.map f, u.U.map f, u.W.map f⟩

/-- Both solution conditions on the same arrow. -/
def Preserves (x : Patch i R) (y : Patch j R) (M : Matrix j.Amb i.Amb R) : Prop :=
  GraphCarries M x.X y.X ∧ GraphCarries M (x.X + x.Y) (y.X + y.Y)

theorem Preserves.map (f : R →+* S) {x : Patch i R} {y : Patch j R}
    {M : Matrix j.Amb i.Amb R} (h : Preserves x y M) :
    Preserves (x.map f) (y.map f) (M.map f) := by
  have hh := h.2.map f
  rw [Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f)] at hh
  exact ⟨h.1.map f, hh⟩

section Linearize

variable (x : Patch i R) (y : Patch j R)

/-- Translate by the first graph and absorb the quadratic term into U. -/
def linearize (M : Matrix j.Amb i.Amb R) : Blocks i j R :=
  ⟨M.toBlocks₁₂, M.toBlocks₁₁ + M.toBlocks₁₂ * (x.X + x.Y),
    M.toBlocks₂₂ - y.X * M.toBlocks₁₂⟩

/-- Reconstruct all four blocks, solving for the lower left block. -/
def assemble (u : Blocks i j R) : Matrix j.Amb i.Amb R :=
  let A := u.U - u.B * (x.X + x.Y)
  let D := u.W + y.X * u.B
  fromBlocks A u.B (y.X * (A + u.B * x.X) - D * x.X) D

theorem preserves_iff (M : Matrix j.Amb i.Amb R) :
    Preserves x y M ↔ GraphCarries M x.X y.X ∧
      (linearize x y M).W * x.Y = y.Y * (linearize x y M).U := by
  unfold Preserves
  apply and_congr_right
  intro h
  rw [graphCarries_iff] at h ⊢
  unfold linearize
  dsimp only
  rw [Matrix.mul_add M.toBlocks₂₂, ← add_assoc, h, Matrix.add_mul,
    Matrix.mul_add M.toBlocks₁₂, ← add_assoc M.toBlocks₁₁,
    Matrix.mul_add y.X (M.toBlocks₁₁ + M.toBlocks₁₂ * x.X), add_assoc,
    Matrix.sub_mul, Matrix.mul_assoc y.X M.toBlocks₁₂]
  rw [add_right_inj, sub_eq_iff_eq_add']

theorem linearize_assemble (u : Blocks i j R) : linearize x y (assemble x y u) = u := by
  apply Blocks.ext <;> simp [linearize, assemble]

theorem assemble_linearize {M : Matrix j.Amb i.Amb R} (h : Preserves x y M) :
    assemble x y (linearize x y M) = M := by
  have hc := (graphCarries_iff _ _ _).mp h.1
  simp only [linearize, assemble, add_sub_cancel_right, sub_add_cancel, ← hc, fromBlocks_toBlocks]

theorem preserves_assemble (u : Blocks i j R) (h : u.W * x.Y = y.Y * u.U) :
    Preserves x y (assemble x y u) := by
  rw [preserves_iff, linearize_assemble]
  refine ⟨?_, h⟩
  simp [assemble, graphCarries_blocks]

theorem linearize_map (M : Matrix j.Amb i.Amb R) (f : R →+* S) :
    linearize (x.map f) (y.map f) (M.map f) = (linearize x y M).map f := by
  apply Blocks.ext <;>
    simp only [linearize, Patch.map, Blocks.map, Matrix.map_add _ (map_add f),
      Matrix.map_sub _ (map_sub f), Matrix.map_mul] <;> rfl

end Linearize

end ThreePlane.Pair
