module

public import Schubert.BCellLiftBasic
public import Schubert.BCellTopology
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Counting the cells of a simply branched covering

For an arbitrary finite cell decomposition containing all distinguished
values among its vertices, each such vertex contributes one fewer lift.
The other counts are multiplied by the degree. Specializing to the two
hemispheres gives the alternating count of the total space.
-/

noncomputable section
namespace Schubert.BCell
open Set Topology
open scoped Classical

variable {X Y V E F : Type} [TopologicalSpace X] {p : Y → X} {D : Set X} {d : ℕ}

namespace Cells
variable (C : Cells X V E F)

theorem finite_vertices [Finite V] (fin : ∀ b, (p ⁻¹' {b}).Finite) :
    Finite (C.Vertices p) := by
  let : ∀ i, Finite ↥(p ⁻¹' {C.vertex i}) := fun i => finite_coe_iff.mpr (fin _)
  unfold Vertices
  infer_instance

theorem card_vertices [Finite V] (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d)
    (sizeBad : ∀ x ∈ D, Nat.card (p ⁻¹' {x}) + 1 = d)
    (hD : D.Finite) (h : D ⊆ range C.vertex) :
    Nat.card (C.Vertices p) + D.ncard = Nat.card V * d := by
  let := Fintype.ofFinite V
  let : ∀ i, Finite ↥(p ⁻¹' {C.vertex i}) := fun i => finite_coe_iff.mpr (fin _)
  have hp : ∑ v : V, (if C.vertex v ∈ D then 1 else 0 : ℕ) = D.ncard := by
    rw [Finset.sum_boole,Nat.cast_id,← ncard_preimage_of_injective_subset_range C.vertex_inj h,
      ncard_eq_toFinset_card _ (hD.preimage C.vertex_inj.injOn)]
    congr 1
    ext v
    simp
  unfold Vertices
  rw [Nat.card_sigma,← hp,← Finset.sum_add_distrib]
  calc
    _ = ∑ _v : V, d := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : C.vertex v ∈ D
      · rw [ite_eq_left hv]
        exact sizeBad _ hv
      rw [ite_eq_right hv,add_zero]
      exact size _ hv
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem lift_count [Finite V] (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d)
    (sizeBad : ∀ x ∈ D, Nat.card (p ⁻¹' {x}) + 1 = d)
    (hD : D.Finite) (h : D ⊆ range C.vertex) :
    (Nat.card (C.Vertices p) : ℤ) - Nat.card (E × Fin d) + Nat.card (F × Fin d) =
      ((Nat.card V : ℤ) - Nat.card E + Nat.card F) * d - D.ncard := by
  have hv : (Nat.card (C.Vertices p) : ℤ) + D.ncard = (Nat.card V : ℤ) * d :=
    by exact_mod_cast C.card_vertices fin size sizeBad hD h
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin]
  push_cast
  linarith

end Cells

/-- The actual total space admits a finite cellular decomposition with
the indicated Euler characteristic. -/
theorem lift_hemispheres [TopologicalSpace Y] [T2Space X] [T2Space Y] [CompactSpace Y]
    {T : Finset ℝ} (cp : Continuous p) (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (op : IsOpenMap p) (cov : IsCoveringMapOn p Dᶜ)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d)
    (sizeBad : ∀ x ∈ D, Nat.card (p ⁻¹' {x}) + 1 = d)
    (hD : D.Finite) (C : Cells X (Option ↥T) (Option ↥T) Bool) (h : D ⊆ range C.vertex) :
    ∃ (V E F : Type) (_ : Finite V) (_ : Finite E) (_ : Finite F) (_ : Cells Y V E F),
      (Nat.card V : ℤ) - Nat.card E + Nat.card F = 2 * (d : ℤ) - D.ncard := by
  obtain ⟨L⟩ := C.exists_lift cp fin op cov size h
  refine ⟨_,_,_,C.finite_vertices fin,inferInstance,inferInstance,L,?_⟩
  rw [C.lift_count fin size sizeBad hD h,sub_self,zero_add]
  norm_num [Nat.card_eq_fintype_card]

end Schubert.BCell
