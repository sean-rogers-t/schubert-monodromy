module

public import Schubert.GrassGraph
public import Schubert.EliminateMark

@[expose] public section

/-!
# Unmarked incidence in Grassmannian graph charts

Each input graph has a unique frame whose projection onto the chart domain
is the identity. In this frame, a common unimodular vector in the solution
and the input is equivalent to an unmarked intersection in coefficient
coordinates. On the open locus of split projected tails, the moving
coordinates and the unmarked graph coordinates are equivalent. This
equivalence preserves the solution graph and the projection to the inputs.
-/

noncomputable section
namespace Schubert.GrassIncidence
open Matrix FrameMap GrassGraph

/-- Two submodules share a vector spanning a split copy of the base ring
in the ambient module. -/
def MeetsLine {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (H P : Submodule R V) : Prop :=
  ∃ x : V, x ∈ H ∧ x ∈ P ∧ ∃ φ : V →ₗ[R] R, φ x = 1

/-- The chart splittings for the individual input Grassmannians. -/
abbrev Splittings (R α β : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (γ : ι → Type*) :=
  ∀ i, ((α → R) × (β → R)) ≃ₗ[R] (R × (Fin (d i) → R)) × (γ i → R)

/-- Graph coordinates in all the input charts. -/
abbrev Coordinates (R : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (γ : ι → Type*) :=
  ∀ i, (R × (Fin (d i) → R)) →ₗ[R] (γ i → R)

variable {R α β ι : Type*} [CommRing R] {d : ι → ℕ} {γ : ι → Type*}

/-- Store a family of linear maps by its first columns and remaining columns. -/
def pack (M : ∀ i, (R × (Fin (d i) → R)) →ₗ[R] ((α → R) × (β → R))) :
    Target R α β d :=
  ((fun i ↦ (M i (1, 0)).2), (fun i ↦ (M i (1, 0)).1),
    (fun i ↦ Matrix.of fun r j ↦ (M i (0, Pi.single j 1)).1 r),
    fun i ↦ Matrix.of fun r j ↦ (M i (0, Pi.single j 1)).2 r)

@[simp] theorem pack_frameLin (F : Target R α β d) : pack (frameLin F) = F := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp [pack, frameLin_apply]
  · funext i
    simp [pack, frameLin_apply]
  · funext i
    apply Matrix.ext
    intro r j
    simp [pack, frameLin_apply]
  · funext i
    apply Matrix.ext
    intro r j
    simp [pack, frameLin_apply]

@[simp] theorem frameLin_pack
    (M : ∀ i, (R × (Fin (d i) → R)) →ₗ[R] ((α → R) × (β → R))) (i : ι) :
    frameLin (pack M) i = M i := by
  have one : frameLin (pack M) i (1, 0) = M i (1, 0) := by
    simp [frameLin_apply, pack]
  have single (j : Fin (d i)) :
      frameLin (pack M) i (0, Pi.single j 1) = M i (0, Pi.single j 1) := by
    apply Prod.ext <;> funext r <;> simp [frameLin_apply, pack]
  apply LinearMap.ext
  rintro ⟨t, x⟩
  have expand : (t, x) = t • (1, (0 : Fin (d i) → R)) +
      ∑ j, x j • ((0 : R), Pi.single j (1 : R)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  simp only [map_add, map_sum, map_smul, one, single]

variable (e : Splittings R α β d γ)

/-- Canonical input frames in the chosen graph charts. -/
def y (W : Coordinates R d γ) : Target R α β d :=
  pack fun i ↦ incl (e i) (W i)

@[simp] theorem frameLin_y (W : Coordinates R d γ) (i : ι) :
    frameLin (y e W) i = incl (e i) (W i) :=
  frameLin_pack _ i

/-- The free coordinates of an input frame after normalizing its projection. -/
def coordinates (F : Target R α β d) : Coordinates R d γ :=
  fun i ↦ (vert (e i)).comp (frameLin F i)

@[simp] theorem coordinates_y (W : Coordinates R d γ) : coordinates e (y e W) = W := by
  funext i
  apply LinearMap.ext
  intro x
  rw [coordinates, LinearMap.comp_apply, frameLin_y, vert_incl]

/-- The projection of every input frame onto the chart domain is the identity. -/
def Normalized (F : Target R α β d) : Prop :=
  ∀ i, (proj (e i)).comp (frameLin F i) = LinearMap.id

theorem normalized_y (W : Coordinates R d γ) : Normalized e (y e W) := by
  intro i
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, frameLin_y, proj_incl, LinearMap.id_apply]

theorem y_coordinates (F : Target R α β d) (h : Normalized e F) :
    y e (coordinates e F) = F := by
  have eq : (fun i ↦ incl (e i) (coordinates e F i)) = frameLin F := by
    funext i
    apply LinearMap.ext
    intro x
    apply (e i).injective
    rw [incl_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext (LinearMap.congr_fun (h i) x).symm rfl
  rw [y, eq, pack_frameLin]

theorem exists_y_iff (F : Target R α β d) :
    (∃ W, y e W = F) ↔ ∀ i, (proj (e i)).comp (frameLin F i) = LinearMap.id := by
  constructor
  · rintro ⟨W, rfl⟩
    exact normalized_y e W
  · exact fun h ↦ ⟨_, y_coordinates e F h⟩

/-- Canonical frames are in bijection with the input chart coordinates. -/
def targetEquiv : Coordinates R d γ ≃ {F : Target R α β d // Normalized e F} where
  toFun W := ⟨y e W, normalized_y e W⟩
  invFun F := coordinates e F.val
  left_inv := coordinates_y e
  right_inv F := Subtype.ext (y_coordinates e F.val F.property)

variable [Fintype α] [Fintype β] [∀ i, Fintype (γ i)]

/-- The solution Grassmannian point represented by a matrix. -/
def H (X : Matrix β α R) :
    Module.Grassmannian R ((α → R) × (β → R)) (Fintype.card β) :=
  point (LinearEquiv.refl R _) (Pi.basisFun R β) X.mulVecLin

theorem mem_H (X : Matrix β α R) (x : (α → R) × (β → R)) :
    x ∈ (H X).toSubmodule ↔ x.2 = X *ᵥ x.1 := by
  rw [H, mem_point, vert_apply, proj_apply, LinearEquiv.refl_apply, mulVecLin_apply]

/-- The input Grassmannian point represented in the i-th chart. -/
def input (i : ι) (W : (R × (Fin (d i) → R)) →ₗ[R] (γ i → R)) :
    Module.Grassmannian R ((α → R) × (β → R)) (Fintype.card (γ i)) :=
  point (e i) (Pi.basisFun R (γ i)) W

omit [Fintype α] [Fintype β] in
theorem input_toSubmodule (W : Coordinates R d γ) (i : ι) :
    (input e i (W i)).toSubmodule = LinearMap.range (frameLin (y e W) i) := by
  rw [frameLin_y]
  rfl

/-- In the normalized input frames, the unmarked incidence condition is
exactly the existence of a common unimodular vector in each intersection. -/
theorem meetsChart_iff (X : Matrix β α R) (W : Coordinates R d γ) :
    MeetsChart X (y e W) ↔
      ∀ i, MeetsLine (H X).toSubmodule (input e i (W i)).toSubmodule := by
  apply forall_congr'
  intro i
  rw [input_toSubmodule]
  constructor
  · rintro ⟨c, ⟨g, hg⟩, h⟩
    refine ⟨_, (mem_H X _).mpr h, ⟨c, rfl⟩, g.comp (proj (e i)), ?_⟩
    rw [LinearMap.comp_apply, frameLin_y, proj_incl, hg]
  · rintro ⟨x, hx, ⟨c, rfl⟩, φ, hφ⟩
    exact ⟨c, ⟨φ.comp (frameLin (y e W) i), hφ⟩, (mem_H X _).mp hx⟩

omit [Fintype β] in
theorem meetsChart_iff_existsUnique (X : Matrix β α R) (F : Target R α β d)
    (op : OpenTail X F) :
    MeetsChart X F ↔ ∃! z : Source R α β d, forget z = F ∧ z.1.1 = X := by
  constructor
  · intro meets
    obtain ⟨l, inc, uniq⟩ := existsUnique_mark X F op meets
    let p : Incidence R α β d := ⟨((X, l), F), inc⟩
    refine ⟨incidenceEquiv.symm p, ⟨forget_incidenceEquiv_symm p, rfl⟩, ?_⟩
    rintro z ⟨hf, hx⟩
    have hi := incident_forget z
    rw [hx, hf] at hi
    apply incidenceEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (Prod.ext hx (uniq _ hi)) hf)
  · rintro ⟨z, ⟨hf, hx⟩, _⟩
    rw [← hf, ← hx]
    exact (incident_forget z).meetsChart

/-- Once the projected tails split, the unmarked Grassmannian conditions
determine all the moving coordinates, including the marks. -/
theorem meetsLine_iff_existsUnique (X : Matrix β α R) (W : Coordinates R d γ)
    (op : OpenTail X (y e W)) :
    (∀ i, MeetsLine (H X).toSubmodule (input e i (W i)).toSubmodule) ↔
      ∃! z : Source R α β d, forget z = y e W ∧ z.1.1 = X :=
  (meetsChart_iff e X W).symm.trans (meetsChart_iff_existsUnique X (y e W) op)

/-- The moving chart with normalized input frames and split projected tails. -/
abbrev Moving :=
  {z : Source R α β d // OpenTail z.1.1 (forget z) ∧ Normalized e (forget z)}

/-- Unmarked incidence in the solution and input graph coordinates. -/
abbrev Unmarked :=
  {p : Matrix β α R × Coordinates R d γ //
    OpenTail p.1 (y e p.2) ∧
    ∀ i, MeetsLine (H p.1).toSubmodule (input e i (p.2 i)).toSubmodule}

/-- Discard the markings and read the input graph coordinates. -/
def dropMarks (z : Moving e) : Unmarked e := by
  refine ⟨(z.val.1.1, coordinates e (forget z.val)), ?_, ?_⟩
  · change OpenTail z.val.1.1 (y e (coordinates e (forget z.val)))
    rw [y_coordinates e _ z.property.2]
    exact z.property.1
  · apply (meetsChart_iff e z.val.1.1 (coordinates e (forget z.val))).mp
    rw [y_coordinates e _ z.property.2]
    exact (incident_forget z.val).meetsChart

theorem dropMarks_bijective : Function.Bijective (dropMarks e) := by
  constructor
  · intro u v h
    have hx : u.val.1.1 = v.val.1.1 := congrArg (fun p ↦ p.val.1) h
    have hw : coordinates e (forget u.val) = coordinates e (forget v.val) :=
      congrArg (fun p ↦ p.val.2) h
    have hf : forget u.val = forget v.val :=
      (y_coordinates e _ u.property.2).symm.trans
        ((congrArg (y e) hw).trans (y_coordinates e _ v.property.2))
    have uniq := (meetsChart_iff_existsUnique _ _ v.property.1).mp
      (incident_forget v.val).meetsChart
    exact Subtype.ext (uniq.unique ⟨hf, hx⟩ ⟨rfl, rfl⟩)
  · intro p
    obtain ⟨z, hf, hx⟩ :=
      ((meetsLine_iff_existsUnique e _ _ p.property.1).mp p.property.2).exists
    have op : OpenTail z.1.1 (forget z) := by
      rw [hx, hf]
      exact p.property.1
    have norm : Normalized e (forget z) := by
      rw [hf]
      exact normalized_y e _
    refine ⟨⟨z, op, norm⟩, ?_⟩
    exact Subtype.ext (Prod.ext hx ((congrArg (coordinates e) hf).trans (coordinates_y e _)))

/-- The moving slice and the unmarked Grassmannian chart have the same
ring points, with the same projection to the normalized input frames. -/
def equiv : Moving e ≃ Unmarked e :=
  Equiv.ofBijective (dropMarks e) (dropMarks_bijective e)

@[simp] theorem equiv_graph (z : Moving e) : (equiv e z).val.1 = z.val.1.1 := rfl

@[simp] theorem equiv_y (z : Moving e) : y e (equiv e z).val.2 = forget z.val :=
  y_coordinates e _ z.property.2

@[simp] theorem equiv_symm_graph (p : Unmarked e) :
    ((equiv e).symm p).val.1.1 = p.val.1 :=
  congrArg (fun q ↦ q.val.1) ((equiv e).apply_symm_apply p)

@[simp] theorem equiv_symm_forget (p : Unmarked e) :
    forget ((equiv e).symm p).val = y e p.val.2 := by
  rw [← equiv_y, Equiv.apply_symm_apply]

end Schubert.GrassIncidence
