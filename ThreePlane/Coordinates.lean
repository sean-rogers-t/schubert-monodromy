module

public import ThreePlane.Parameters

/-!
# Velocities of frames over a field extension

A frame is a basis of the standard vector space. The linear operator
sending each frame vector to its coordinate derivative is the matrix
δG G⁻¹. Its values on the basis recover all derivatives of entries.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {K L n ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Coordinatewise application of a field derivation. -/
def coordinateDerivative (D : Derivation K L L) : (n → L) →+ (n → L) where
  toFun v i := D (v i)
  map_zero' := funext fun _ => map_zero D
  map_add' u v := funext fun i => map_add D (u i) (v i)

@[simp] theorem coordinateDerivative_apply (D : Derivation K L L) (v : n → L) (i : n) :
    coordinateDerivative D v i = D (v i) := rfl

theorem coordinateDerivative_product (D : Derivation K L L) (a b : L) :
    D (a * b) = D a * b + a * D b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

theorem coordinateDerivative_smul (D : Derivation K L L) (a : L) (v : n → L) :
    coordinateDerivative D (a • v) = D a • v + a • coordinateDerivative D v :=
  funext fun i => coordinateDerivative_product D a (v i)

variable (K) in
/-- The unique linear operator whose value on each column is its derivative. -/
def frameVelocity (G : Basis n L (n → L)) :
    Derivation K L L →ₗ[L] End L (n → L) where
  toFun D := G.constr L (fun j => coordinateDerivative D (G j))
  map_add' D D' := map_add (G.constr L) (fun j => coordinateDerivative D (G j))
    (fun j => coordinateDerivative D' (G j))
  map_smul' a D := map_smul (G.constr L) a (fun j => coordinateDerivative D (G j))

@[simp] theorem frameVelocity_basis (G : Basis n L (n → L)) (D : Derivation K L L) (j : n) :
    frameVelocity K G D (G j) = coordinateDerivative D (G j) :=
  G.constr_basis L (fun i => coordinateDerivative D (G i)) j

/-- Every span of selected columns moves with the same frame velocity.
The statement applies to all steps of a complete flag at once. -/
theorem frameVelocity_span (G : Basis n L (n → L)) (D : Derivation K L L)
    (S : Set n) (x : n → L) (hx : x ∈ Submodule.span L (G '' S)) :
    coordinateDerivative D x - frameVelocity K G D x ∈ Submodule.span L (G '' S) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, _, rfl⟩ := hv
    rw [frameVelocity_basis, sub_self]
    exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul a v hv ih =>
    rw [coordinateDerivative_smul, map_smul, add_sub_assoc, ← smul_sub]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ ih)

/-- No entry derivative is lost when replacing δG by δG G⁻¹. -/
theorem frameVelocity_eq_zero_iff (G : Basis n L (n → L)) (D : Derivation K L L) :
    frameVelocity K G D = 0 ↔ ∀ c r, D (G c r) = 0 := by
  constructor
  · intro h c r
    have he := LinearMap.congr_fun h (G c)
    rw [frameVelocity_basis] at he
    exact congrFun he r
  · intro h
    apply G.ext
    intro c
    rw [frameVelocity_basis]
    exact funext (h c)

/-- Index entries by frame, column and row. -/
def frameEntries (G : ι → Basis n L (n → L)) : ι × n × n → L :=
  fun p => G p.1 p.2.1 p.2.2

variable (K) in
/-- All input frame velocities from a single derivation of the common field. -/
def frameFamilyVelocity (G : ι → Basis n L (n → L)) :
    Derivation K L L →ₗ[L] (ι → End L (n → L)) :=
  LinearMap.pi (fun i => frameVelocity K (G i))

variable (K) in
/-- Joint velocity of one distinguished frame and a family of input frames. -/
def jointFrameVelocity (G₀ : Basis n L (n → L)) (G : ι → Basis n L (n → L)) :
    Derivation K L L →ₗ[L] End L (n → L) × (ι → End L (n → L)) :=
  (frameVelocity K G₀).prod (frameFamilyVelocity K G)

variable (K) in
theorem frameFamilyVelocity_ker (G : ι → Basis n L (n → L)) :
    (frameFamilyVelocity K G).ker = (parameterMap K (frameEntries G)).ker := by
  apply Submodule.ext
  intro D
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun p => (frameVelocity_eq_zero_iff (G p.1) D).mp (congrFun h p.1) p.2.1 p.2.2
  · intro h
    exact funext fun i => (frameVelocity_eq_zero_iff (G i) D).mpr
      (fun c r => congrFun h (i, c, r))

variable (K) in
theorem jointFrameVelocity_ker (G₀ : Basis n L (n → L)) (G : ι → Basis n L (n → L)) :
    (jointFrameVelocity K G₀ G).ker =
      (parameterMap K (frameEntries (Option.elim' G₀ G))).ker := by
  apply Submodule.ext
  intro D
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    apply funext
    rintro ⟨i, c, r⟩
    cases i with
    | none => exact (frameVelocity_eq_zero_iff G₀ D).mp (congrArg Prod.fst h) c r
    | some i =>
      exact (frameVelocity_eq_zero_iff (G i) D).mp (congrFun (congrArg Prod.snd h) i) c r
  · intro h
    exact Prod.ext ((frameVelocity_eq_zero_iff G₀ D).mpr (fun c r => congrFun h (none, c, r)))
      (funext fun i => (frameVelocity_eq_zero_iff (G i) D).mpr
        (fun c r => congrFun h (some i, c, r)))

variable (K) in
/-- Forgetting the distinguished velocity retains exactly the velocities
of the input frames, using derivations of the same source field. -/
theorem jointFrameVelocity_snd (G₀ : Basis n L (n → L)) (G : ι → Basis n L (n → L)) :
    (jointFrameVelocity K G₀ G).range.map
      (LinearMap.snd L (End L (n → L)) (ι → End L (n → L))) =
        (frameFamilyVelocity K G).range := by
  rw [← LinearMap.range_comp]
  rfl

/-- For every pair of velocities in the joint image there is one derivation
that moves the span of any subset of columns in every frame. -/
theorem jointFrameVelocity_spans {G₀ : Basis n L (n → L)} {G : ι → Basis n L (n → L)}
    {p : End L (n → L) × (ι → End L (n → L))}
    (hp : p ∈ (jointFrameVelocity K G₀ G).range) :
    ∃ D : Derivation K L L,
      (∀ S : Set n, ∀ x ∈ Submodule.span L (G₀ '' S),
        coordinateDerivative D x - p.1 x ∈ Submodule.span L (G₀ '' S)) ∧
      (∀ i, ∀ S : Set n, ∀ x ∈ Submodule.span L (G i '' S),
        coordinateDerivative D x - p.2 i x ∈ Submodule.span L (G i '' S)) := by
  obtain ⟨D, rfl⟩ := hp
  exact ⟨D, frameVelocity_span G₀ D, fun i => frameVelocity_span (G i) D⟩

variable [CharZero K] [Finite n] [Finite ι]

variable (K) in
/-- Dimension of the simultaneous velocities of all frame entries. -/
theorem jointFrameVelocity_finrank (G₀ : Basis n L (n → L)) (G : ι → Basis n L (n → L)) :
    finrank L (jointFrameVelocity K G₀ G).range =
      (Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range (frameEntries (Option.elim' G₀ G))))).toNat :=
  finrank_of_parameterMap_ker _ (jointFrameVelocity_ker K G₀ G)

variable (K) in
/-- Dimension after forgetting the distinguished frame. Here only input
entries occur on the right hand side. -/
theorem jointFrameVelocity_target_finrank (G₀ : Basis n L (n → L))
    (G : ι → Basis n L (n → L)) :
    finrank L ((jointFrameVelocity K G₀ G).range.map
      (LinearMap.snd L (End L (n → L)) (ι → End L (n → L)))) =
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (frameEntries G)))).toNat := by
  rw [jointFrameVelocity_snd]
  exact finrank_of_parameterMap_ker _ (frameFamilyVelocity_ker K G)

/-- If the joint frame entries generate L, its transcendence degree gives
the full source rank. -/
theorem jointFrameVelocity_finrank_of_adjoin_eq_top {G₀ : Basis n L (n → L)}
    {G : ι → Basis n L (n → L)}
    (h : IntermediateField.adjoin K (Set.range (frameEntries (Option.elim' G₀ G))) = ⊤) :
    finrank L (jointFrameVelocity K G₀ G).range = (Algebra.trdeg K L).toNat := by
  rw [jointFrameVelocity_finrank, h, (IntermediateField.topEquiv (F := K) (E := L)).trdeg_eq]

end ThreePlane
