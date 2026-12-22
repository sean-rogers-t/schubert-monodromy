module

public import Schubert.BCellBasic
public import Schubert.BGenCube
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-! # Lifting all cells of positive dimension -/

noncomputable section
namespace Schubert.BCell
open Metric Set Topology
variable {X Y A I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} {D : Set X} {d : ℕ}

/-- Each interior point has one lift per sheet. The formulas extend to
closed cubes, but we only use disjointness on the interiors. -/
structure Sheets [MetricSpace A] [Zero A] (p : Y → X) (d : ℕ) (f : I → A → X) where
  lift : I × Fin d → A → Y
  cont : ∀ i, ContinuousOn (lift i) (closedBall 0 1)
  proj : ∀ i x, x ∈ closedBall 0 1 → p (lift i x) = f i.1 x
  inj : ∀ i x, x ∈ ball 0 1 → Function.Injective (fun j => lift (i,j) x)
  sur : ∀ i x, x ∈ ball 0 1 → ∀ y, p y = f i x → ∃ j, lift (i,j) x = y

theorem exists_sheets [NormedAddCommGroup A] [NormedSpace ℝ A] [LocallyPathConnectedSpace A]
    [T2Space X] [T2Space Y] [CompactSpace Y] (cp : Continuous p)
    (fin : ∀ b, (p ⁻¹' {b}).Finite) (op : IsOpenMap p) (cov : IsCoveringMapOn p Dᶜ)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d) {f : I → A → X}
    (cf : ∀ i, ContinuousOn (f i) (closedBall 0 1))
    (good : ∀ i, ∀ x ∈ ball 0 1, f i x ∉ D) : Nonempty (Sheets p d f) := by
  choose G hc hπ hi hs using fun i => BGen.cube_lifts cp fin op cov size (cf i) (good i)
  exact ⟨fun i => G i.1 i.2,fun i => hc i.1 i.2,fun i => hπ i.1 i.2,
    fun i x hx => hi i x (ball_subset_closedBall hx) (good i x hx),
    fun i x hx => hs i x (ball_subset_closedBall hx)⟩

namespace Sheets
variable [MetricSpace A] [Zero A] {f : I → A → X} (S : Sheets p d f)

omit [TopologicalSpace X] in
theorem over (i : I × Fin d) {x : A} (hx : x ∈ ball 0 1) :
    p (S.lift i x) = f i.1 x := S.proj i x (ball_subset_closedBall hx)

omit [TopologicalSpace X] in
theorem boundary (i : I × Fin d) {x : A} (hx : x ∈ sphere 0 1) :
    p (S.lift i x) = f i.1 x := S.proj i x (sphere_subset_closedBall hx)

theorem embedding (cp : Continuous p)
    (hf : ∀ i, IsEmbedding ((ball 0 1).domRestrict (f i))) (i : I × Fin d) :
    IsEmbedding ((ball 0 1).domRestrict (S.lift i)) := by
  apply IsEmbedding.of_comp ((S.cont i).mono ball_subset_closedBall).domRestrict cp
  rw [show p ∘ (ball 0 1).domRestrict (S.lift i) = (ball 0 1).domRestrict (f i.1) from
    funext fun x => S.over i x.property]
  exact hf i.1

omit [TopologicalSpace X] in
theorem injective (hf : ∀ i k, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, f i x = f k y → i = k ∧ x = y)
    (i k : I × Fin d) (x : A) (hx : x ∈ ball 0 1) (y : A) (hy : y ∈ ball 0 1)
    (h : S.lift i x = S.lift k y) : i = k ∧ x = y := by
  rcases i with ⟨i,j⟩
  rcases k with ⟨k,l⟩
  have e : f i x = f k y := (S.over (i,j) hx).symm.trans
    ((congrArg p h).trans (S.over (k,l) hy))
  obtain ⟨rfl,rfl⟩ := hf i k x hx y hy e
  exact ⟨Prod.ext rfl (S.inj i x hx h),rfl⟩

omit [TopologicalSpace X] in
theorem covered {y : Y} (h : ∃ i, p y ∈ f i '' ball 0 1) :
    ∃ i, y ∈ S.lift i '' ball 0 1 := by
  obtain ⟨i,x,hx,e⟩ := h
  obtain ⟨j,hj⟩ := S.sur i x hx y e.symm
  exact ⟨(i,j),x,hx,hj⟩

end Sheets

namespace Cells
variable {V E F : Type} (C : Cells X V E F)

/-- A lifted vertex remembers only its point in the fiber and its base vertex. -/
abbrev Vertices (p : Y → X) := Σ v : V, ↥(p ⁻¹' {C.vertex v})

def liftedVertex (p : Y → X) (v : C.Vertices p) : Y := v.2.val

omit [TopologicalSpace Y] in
theorem liftedVertex_inj (p : Y → X) : Function.Injective (C.liftedVertex p) := by
  rintro ⟨i,y⟩ ⟨j,z⟩ (h : y.val = z.val)
  have hy : p y.val = C.vertex i := y.property
  have hz : p z.val = C.vertex j := z.property
  have e := C.vertex_inj (hy.symm.trans ((congrArg p h).trans hz))
  subst j
  rw [Subtype.ext h]

omit [TopologicalSpace Y] in
theorem liftedVertex_covered {y : Y} (h : p y ∈ range C.vertex) :
    y ∈ range (C.liftedVertex p) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨⟨i,⟨y,hi.symm⟩⟩,rfl⟩

/-- Glue the lifted cubes using the topology of the total space. -/
def lift (cp : Continuous p) (U : Sheets p d C.edge) (W : Sheets p d C.face) :
    Cells Y (C.Vertices p) (E × Fin d) (F × Fin d) where
  vertex := C.liftedVertex p
  edge := U.lift
  face := W.lift
  vertex_inj := C.liftedVertex_inj p
  edge_cont := U.cont
  face_cont := W.cont
  edge_emb := U.embedding cp C.edge_emb
  face_emb := W.embedding cp C.face_emb
  edge_inj := U.injective C.edge_inj
  face_inj := W.injective C.face_inj
  edge_ne_vertex i x hx v h := C.edge_ne_vertex i.1 x hx v.1
    ((U.over i hx).symm.trans ((congrArg p h).trans v.2.property))
  face_ne_vertex i x hx v h := C.face_ne_vertex i.1 x hx v.1
    ((W.over i hx).symm.trans ((congrArg p h).trans v.2.property))
  face_ne_edge i x hx k y hy h := C.face_ne_edge i.1 x hx k.1 y hy
    ((W.over i hx).symm.trans ((congrArg p h).trans (U.over k hy)))
  edge_boundary i x hx := C.liftedVertex_covered
    (by rw [U.boundary i hx]; exact C.edge_boundary i.1 x hx)
  face_boundary i x hx := by
    have h := C.face_boundary i.1 x hx
    rw [← W.boundary i hx] at h
    exact h.imp C.liftedVertex_covered U.covered
  covered y := (C.covered (p y)).imp C.liftedVertex_covered (Or.imp U.covered W.covered)

/-- Branching over vertices alone suffices for a lift with the indicated
cell indexing, independently of the number of points in each special fiber. -/
theorem exists_lift [T2Space X] [T2Space Y] [CompactSpace Y]
    (cp : Continuous p) (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (op : IsOpenMap p) (cov : IsCoveringMapOn p Dᶜ)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d) (h : D ⊆ range C.vertex) :
    Nonempty (Cells Y (C.Vertices p) (E × Fin d) (F × Fin d)) := by
  have eg (i : E) (x : ℝ) (hx : x ∈ ball 0 1) : C.edge i x ∉ D := by
    intro ha
    obtain ⟨v,hv⟩ := h ha
    exact C.edge_ne_vertex i x hx v hv.symm
  have fg (i : F) (x : ℝ × ℝ) (hx : x ∈ ball 0 1) : C.face i x ∉ D := by
    intro ha
    obtain ⟨v,hv⟩ := h ha
    exact C.face_ne_vertex i x hx v hv.symm
  obtain ⟨U⟩ := exists_sheets cp fin op cov size C.edge_cont eg
  obtain ⟨W⟩ := exists_sheets cp fin op cov size C.face_cont fg
  exact ⟨C.lift cp U W⟩

end Cells
end Schubert.BCell
