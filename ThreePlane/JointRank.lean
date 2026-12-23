module

public import ThreePlane.Tangent
public import ThreePlane.Trace
public import ThreePlane.Adapted
public import ThreePlane.Pivots

/-!
# Dimension of the framed joint incidence directions

The change of variables from flag motions to relative motions separates
the constraints while retaining the free motion of the solution frame.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The allowed relative velocities for one collection of row constraints. -/
def relativeSpace (K L : J → Submodule F V) : Submodule F (End F V) where
  carrier := {Z | ∀ j, ∀ x ∈ K j, Z x ∈ L j}
  zero_mem' := by intro j x _; simp
  add_mem' := by
    intro Z Z' h h' j x hx
    exact (L j).add_mem (h j x hx) (h' j x hx)
  smul_mem' := by
    intro a Z h j x hx
    exact (L j).smul_mem a (h j x hx)

/-- Replace each flag velocity `Y i` by `X - Y i`. This splits the joint
conditions for arbitrary subspaces, without an independence assumption. -/
def jointEquivRelative (H : Submodule F V) (U : ι → J → Submodule F V) :
    joint H U ≃ₗ[F]
      End F V × ((i : ι) → relativeSpace (fun j ↦ H ⊓ U i j) (fun j ↦ H ⊔ U i j)) where
  toFun p := (p.val.1, fun i ↦ ⟨p.val.1 - p.val.2 i, p.property i⟩)
  invFun q := ⟨(q.1, fun i ↦ q.1 - (q.2 i).val), by
    intro i
    change ∀ j, ∀ x ∈ H ⊓ U i j, (q.1 - (q.1 - (q.2 i).val)) x ∈ H ⊔ U i j
    rw [sub_sub_cancel]
    exact (q.2 i).property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (funext fun i ↦ sub_sub_cancel _ _)
  right_inv q := by
    exact Prod.ext rfl (funext fun i ↦ Subtype.ext (sub_sub_cancel _ _))
  map_add' p q := by
    exact Prod.ext rfl (funext fun i ↦ Subtype.ext (add_sub_add_comm _ _ _ _))
  map_smul' a p := by
    exact Prod.ext rfl (funext fun i ↦ Subtype.ext (smul_sub _ _ _).symm)

variable [FiniteDimensional F V]

/-- Trace duality identifies the row span with the annihilator of the allowed
relative velocities. In the endomorphism case, `traceRows` and `rowSpan` coincide
by definition. -/
theorem map_rowSpan_tracePair (K L : J → Submodule F V) :
    (rowSpan K (fun j ↦ (L j).dualAnnihilator)).map tracePair =
      (relativeSpace K L).dualAnnihilator := by
  ext ω
  rw [Submodule.mem_map, Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (mem_traceRows_iff (K := K) (L := L)).mp hA
  · intro hω
    obtain ⟨A, rfl⟩ := tracePair_bijective.2 ω
    exact ⟨A, (mem_traceRows_iff (K := K) (L := L)).mpr hω, rfl⟩

theorem finrank_relativeSpace_add_rowSpan (K L : J → Submodule F V) :
    finrank F (relativeSpace K L) + finrank F (rowSpan K (fun j ↦ (L j).dualAnnihilator)) =
      finrank F (End F V) := by
  have h := (Submodule.equivMapOfInjective tracePair tracePair_bijective.1
    (rowSpan K (fun j ↦ (L j).dualAnnihilator))).finrank_eq
  rw [h, map_rowSpan_tracePair]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

variable [Fintype ι]

/-- The codimension of the joint directions is the sum of the dimensions
of the row spans for the individual inputs. No rank assumption is needed. -/
theorem finrank_joint_add_rowSpans (H : Submodule F V) (U : ι → J → Submodule F V) :
    finrank F (joint H U) +
      (∑ i, finrank F (rowSpan (fun j ↦ H ⊓ U i j)
        (fun j ↦ (H ⊔ U i j).dualAnnihilator))) =
      finrank F (End F V × (ι → End F V)) := by
  rw [(jointEquivRelative H U).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    finrank_relativeSpace_add_rowSpan (fun j ↦ H ⊓ U i j) (fun j ↦ H ⊔ U i j))

variable {k m : ℕ} {H : Submodule F V} {U : ι → Fin k → Submodule F V}

/-- For nested inputs at exact ranks, every dual row contributes its dimension. -/
theorem finrank_joint_add_dualRows (hU : ∀ i, Monotone (U i))
    (hK : ∀ i j, finrank F (H ⊓ U i j : Submodule F V) = j.val + 1) :
    finrank F (joint H U) + (∑ i, ∑ j, finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator) =
      finrank F (End F V × (ι → End F V)) := by
  rw [← finrank_joint_add_rowSpans H U]
  apply congrArg (finrank F (joint H U) + ·)
  symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmono : Monotone (fun j ↦ H ⊓ U i j) := fun _ _ h ↦ inf_le_inf_left H (hU i h)
  have hanti : Antitone (fun j ↦ (H ⊔ U i j).dualAnnihilator) :=
    fun _ _ h ↦ Submodule.dualAnnihilator_anti (sup_le_sup_left (hU i h) H)
  exact finrank_rowSpan hmono (hK i) hanti

/-- The dual-row dimension sum is the total area of the selected partitions. -/
theorem sum_finrank_dualRows_eq_area {a : ι → Fin k → ℕ} (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k)
    (hUdim : ∀ i j, finrank F (U i j) = prescribedPivots m (a i) j)
    (hK : ∀ i j, finrank F (H ⊓ U i j : Submodule F V) = j.val + 1) :
    (∑ i, ∑ j, finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator) =
      ∑ i, ∑ j, a i j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq H (U i j)
  have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (H ⊔ U i j)
  have h₂ := ham i j
  rw [hUdim, hK, prescribedPivots] at h₀
  omega

/-- Schubert data of total area `k * m` at exact ranks have joint codimension `k * m`. -/
theorem finrank_joint_add_km {a : ι → Fin k → ℕ} (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k)
    (hU : ∀ i, Monotone (U i))
    (hUdim : ∀ i j, finrank F (U i j) = prescribedPivots m (a i) j)
    (hK : ∀ i j, finrank F (H ⊓ U i j : Submodule F V) = j.val + 1)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    finrank F (joint H U) + k * m = finrank F (End F V × (ι → End F V)) := by
  rw [← harea, ← sum_finrank_dualRows_eq_area ham hn hH hUdim hK]
  exact finrank_joint_add_dualRows hU hK

/-- A complete-flag application including all points of total pivot cost one.
Here exact ranks and the dual-row dimensions are derived from the input flags. -/
theorem finrank_joint_add_km_of_cost_le_one {a : ι → Fin k → ℕ}
    {G : ι → ℕ → Submodule F V} (ha : ∀ i, Antitone (a i)) (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (hcost : (∑ i, pivotCost (prescribedPivots m (a i))
      (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i))) ≤ 1)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    finrank F (joint H (fun i j ↦ G i (prescribedPivots m (a i) j))) + k * m =
      finrank F (End F V × (ι → End F V)) := by
  rw [← harea, ← total_finrank_flagRowSpan_of_cost_le_one ha ham hn hH hG hdim hsch hcost]
  exact finrank_joint_add_rowSpans H (fun i j ↦ G i (prescribedPivots m (a i) j))

end ThreePlane
